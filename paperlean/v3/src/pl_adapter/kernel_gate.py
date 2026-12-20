"""Object lifetimes, overlapping checks and positive-only dual acceptance."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict
from pathlib import Path
import subprocess
from time import monotonic_ns
from typing import Callable

from . import nanoda, nanoda_repair
from .dataflow_v3 import BatchFrontend
from .decl_check import verify_declarations
from .ir import sha256_bytes
from .receipt_trust import FileHashes, StockKey, StockVerifier


class KernelGate:
    """One module, one immutable pre-image, and at most one stage-two proposal."""

    def __init__(self, stock: StockVerifier, front: BatchFrontend, module: str,
                 source: Path, setup: Path, args: tuple[str, ...], original: bytes,
                 mode: str, worker: Path | None, worker_sha: str | None, *, separate_tree: bool):
        self.stock, self.front = stock, front
        self.paper = front.binary.parent.parent
        self.module, self.mode = module, mode
        self.source, self.setup, self.args = source, setup, args
        self.original, self.pre = original, sha256_bytes(original)
        self.worker, self.worker_sha = worker, worker_sha
        self.separate_tree = separate_tree
        self.paper_snapshot = None
        self.check: dict = {}
        self.audit: dict = {}
        self.dual: dict | None = None
        self.proposal: bytes | None = None
        self.changes: list[dict] = []
        self.boundaries: list[dict] = []
        self.timings: list[dict] = []
        self.context_roots: list[str] = []
        self.previous_context_check: dict | None = None

    def reuse(self, key: StockKey) -> bool:
        if self.mode == "off":
            return True
        inputs = asdict(key) | nanoda.tool_hashes(self.stock)
        self.dual = self.stock.receipts.lookup_dual(inputs)
        if self.dual is None:
            return False
        self.check = self.dual["payload"]["nanoda_check"]
        return True

    def accept(self, key: StockKey) -> bool:
        """Called only after Stock reobserves the source, setup and imports."""
        if self.mode == "off":
            return True
        if self.check.get("source_sha256") != key.source_sha256:
            raise ValueError("missing replay for Stock image")
        if self.check["verdict"] != "pass":
            return self.mode == "report_only"
        inputs = asdict(key) | nanoda.tool_hashes(self.stock)
        self.dual = self.stock.receipts._publish_dual(inputs, self.check)
        return True

    def _check_tree(self) -> None:
        # A separate PaperLean build tree is outside the Stock receipt's
        # closure. Freeze its generation across native and candidate checks.
        if self.separate_tree:
            live = self.front.index.snapshot(self.source, self.original, self.setup)
            if self.paper_snapshot is not None and self.paper_snapshot != live:
                raise ValueError("PaperLean dependency generation changed")
            self.paper_snapshot = live

    def _paper_object(self, data: bytes) -> Path:
        sha = sha256_bytes(data)
        if sha not in self.front.objects:
            passed, errors = self.front.compile_object(self.source, self.setup, data, self.args)
            if not passed:
                raise ValueError(f"PaperLean audit compile failed: {errors[:2]}")
        return self.front.objects[sha]

    def _audit(self, before: Path, paper: Path, obj: Path) -> dict:
        report = verify_declarations(self.front.binary, before, paper, obj,
                                     timeout=self.stock.timeout)
        if self.worker and self.worker.is_file():
            files = FileHashes()
            original_digest = files.file(self.worker)
            if self.worker_sha is not None and original_digest != self.worker_sha:
                raise ValueError("stale build object")
            # Preloaded imports can select different instances. The fresh
            # comparison above always checks the actual theorem types.
            verify_declarations(self.front.binary, self.worker, paper, obj,
                                timeout=self.stock.timeout, worker_baseline=True)
            if files.file(self.worker) != original_digest:
                raise ValueError("build object changed during candidate verification")
        return report

    def compile(self, data: bytes, obj: Path, candidate: bool,
                compile_stock: Callable[[], subprocess.CompletedProcess]) -> subprocess.CompletedProcess:
        if not candidate and self.mode == "off":
            return compile_stock()

        # All futures join inside the private object directory. Only export
        # and the declaration reader depend on the Stock compiler's output.
        timing = dict(source_sha256=sha256_bytes(data))
        self.timings.append(timing)

        def timed(name, fn, *args):
            start = monotonic_ns()
            try:
                return fn(*args)
            finally:
                timing[name] = [start, monotonic_ns()]

        self._check_tree()
        enabled = self.mode != "off"
        stage_two = self.proposal is not None
        self.check, self.audit, self.dual = {}, {}, None
        with ThreadPoolExecutor(max_workers=4) as pool:
            before = pool.submit(timed, "paper_baseline", self._paper_object, self.original)
            after = pool.submit(timed, "paper_candidate", self._paper_object, data) if candidate else before
            proc = timed("stock", compile_stock)
            if (proc.returncode or not obj.is_file() or not obj.stat().st_size
                    or b"PANIC at " in proc.stderr + proc.stdout):
                return proc

            def audit():
                return timed("declarations", self._audit, before.result(), after.result(), obj)

            declarations = pool.submit(audit)
            if enabled:
                roots, context = timed("selection", nanoda.select_roots, self.paper, self.stock,
                                       obj, self.module)

                # Keep the primary replay identical to a fresh check of the
                # post-image. If a rewrite removed or added a witness, also
                # require the repaired object in the original failing context.
                def previous_context():
                    selection = self.context_roots + roots
                    old = nanoda.export_object(self.stock, obj, selection, "previous")
                    check = nanoda.replay(self.stock, data, old, len(selection), timing,
                                          label="previous_nanoda_bin")
                    check["context_roots"] = len(self.context_roots)
                    return check

                extra = (pool.submit(timed, "previous_context", previous_context)
                         if stage_two and context != self.context_roots else None)
                selection = context + roots
                export = timed("leanexport", nanoda.export_object, self.stock, obj, selection, "proof")
                replay = pool.submit(timed, "nanoda", nanoda.replay, self.stock, data, export,
                                     len(selection), timing)
                if stage_two:
                    try:
                        timed("rescan", nanoda_repair.verify_repair, self.paper, self.stock,
                              self.module, obj, export)
                    except nanoda_repair.KernelBoundary as exc:
                        self.boundaries = exc.entries
                        raise
                self.check = replay.result()
                self.check["context_roots"] = len(context)
                if extra:
                    self.previous_context_check = extra.result()
                    if self.previous_context_check["verdict"] != "pass":
                        raise ValueError("nanoda rejected the repair in the original export context")
                self.context_roots = context
            self.audit = declarations.result()
            if (self.mode == "auto_repair" and self.check["verdict"] == "fail"
                    and not stage_two):
                try:
                    self.proposal, self.changes = timed(
                        "repair", nanoda_repair.repair, self.paper, self.stock, self.module,
                        data, obj, export)
                except nanoda_repair.KernelBoundary as exc:
                    self.boundaries = exc.entries
                    raise
            if self.source.read_bytes() != self.original:
                raise ValueError("source changed during candidate verification")
            self.front.check_inputs()
            self._check_tree()
            return proc
