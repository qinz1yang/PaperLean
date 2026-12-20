"""Stock 4.36.0 acceptance, separate from PaperLean adaptation and Lake traces.

A verifier holds an authentication key outside the build and receipt trees.
Receipts are positive-only. No migration label, unkeyed checksum, compiler
exit code from a manifest, heartbeat, or combined checker result is evidence.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, replace
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import secrets
import stat
import subprocess
import tempfile
from typing import TYPE_CHECKING, Any, Callable, Iterable

if TYPE_CHECKING:
    from .kernel_gate import KernelGate

from . import cli
from .ir import sha256_bytes
from .version_guard import DEFAULT_LOCK_PATH

FORMAT = "pl-stock-acceptance/1"
DUAL_FORMAT = "pl-dual-acceptance/1"
STOCK_VERSION = "4.36.0"
STOCK_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
Json = dict[str, Any]


def canonical(obj: Any) -> bytes:
    return json.dumps(obj, separators=(",", ":"), sort_keys=True, allow_nan=False).encode()


def digest(obj: Any) -> str:
    return sha256_bytes(canonical(obj))


def _unique(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError("duplicate JSON key")
        out[key] = value
    return out


@dataclass(frozen=True)
class StockKey:
    source_sha256: str
    stock_toolchain_commit: str
    lean_options_and_setup_digest: str
    transitive_import_olean_closure_digest: str

    def __post_init__(self):
        for k, v in asdict(self).items():
            length = 40 if k == "stock_toolchain_commit" else 64
            if not isinstance(v, str) or len(v) != length or not re.fullmatch("[a-f0-9]+", v):
                raise ValueError(f"invalid {k}")


@dataclass(frozen=True)
class Verdict:
    status: str  # pass, fail (a real compiler diagnostic), or unknown
    evidence: str
    receipt_status: str
    key: StockKey | None = None
    detail: str = ""

    @property
    def passed(self) -> bool:
        return self.status == "pass" and self.key is not None and self.evidence in {"receipt", "fresh"}


class ReceiptStore:
    """One verifier trust domain. Use a protected, persistent key across runs."""

    def __init__(self, directory: Path | None = None, *, key: bytes | None = None):
        if key is None:
            if directory is not None:
                raise ValueError("persistent receipts require a separate verifier key")
            key = secrets.token_bytes(32)
        if type(key) is not bytes or len(key) < 32:
            raise ValueError("expected at least 32 random key bytes")
        self.directory, self._key = directory, key
        self._memory: dict[StockKey, bytes] = {}
        self._dual: dict[str, bytes] = {}

    def path(self, key: StockKey) -> Path:
        if self.directory is None:
            raise ValueError("memory store")
        return self.directory / (digest([FORMAT, asdict(key)]) + ".json")

    def _positive(self, key: StockKey) -> Json:
        payload = dict(format=FORMAT, version=STOCK_VERSION, kernel="stock-cpp",
                       verdict="pass", inputs=asdict(key))
        mac = hmac.digest(self._key, canonical(payload), "sha256").hex()
        return dict(payload=payload, hmac_sha256=mac)

    def lookup(self, key: StockKey) -> str:
        try:
            if self.directory is None:
                raw = self._memory.get(key)
                if raw is None:
                    return "missing"
            else:
                with self.path(key).open("rb") as f:
                    raw = f.read(8193)
                if len(raw) > 8192:
                    return "invalid"
            obj = json.loads(raw, object_pairs_hook=_unique)
            if isinstance(obj, dict) and any(obj.get(k) in ("clean", "already_clean")
                                              for k in ("status", "label", "verdict")):
                return "legacy_rejected"
            # Comparing the authenticated canonical envelope enforces exact keys,
            # field types, domain, positive verdict and the entire live tuple.
            return "hit" if hmac.compare_digest(canonical(obj), canonical(self._positive(key))) else "invalid"
        except FileNotFoundError:
            return "missing"
        except (OSError, ValueError, TypeError, RecursionError):
            return "invalid"

    def _publish_pass(self, key: StockKey) -> None:
        raw = canonical(self._positive(key))
        if self.directory is None:
            self._memory[key] = raw
            return
        _atomic_write(self.path(key), raw)

    def authenticated(self, key: StockKey) -> Json:
        """Return an envelope only when the store already certifies this exact key."""
        if self.lookup(key) != "hit":
            raise ValueError("missing authenticated Stock receipt")
        return self._positive(key)

    def _dual_envelope(self, inputs: Json, check: Json) -> Json:
        # The Stock-only API has an exact, independently verified schema.
        # Sign positive replay evidence in its own domain without weakening it.
        if (check.get("source_sha256") != inputs["source_sha256"]
                or check.get("verdict") != "pass" or check.get("returncode") != 0
                or check.get("stack_bytes") != 16 << 20 or check.get("num_threads") not in (2, 4)
                or not re.fullmatch("[0-9a-f]{64}", check.get("export_sha256", ""))):
            raise ValueError("missing positive nanoda evidence for this image")
        payload = dict(format=DUAL_FORMAT, version=STOCK_VERSION, inputs=inputs,
                       stock_verified=True, nanoda_verified=True, nanoda_check=check)
        return dict(payload=payload, hmac_sha256=hmac.digest(self._key, canonical(payload), "sha256").hex())

    def _publish_dual(self, inputs: Json, check: Json) -> Json:
        token = digest([DUAL_FORMAT, inputs])
        envelope = self._dual_envelope(inputs, check)
        raw = canonical(envelope)
        if self.directory is None:
            self._dual[token] = raw
        else:
            _atomic_write(self.directory / (token + ".json"), raw)
        return envelope

    def lookup_dual(self, inputs: Json) -> Json | None:
        token = digest([DUAL_FORMAT, inputs])
        try:
            if self.directory is None:
                raw = self._dual[token]
            else:
                with (self.directory / (token + ".json")).open("rb") as f:
                    raw = f.read(8193)
            if len(raw) > 8192:
                return None
            obj = json.loads(raw, object_pairs_hook=_unique)
            expected = self._dual_envelope(inputs, obj["payload"]["nanoda_check"])
            if hmac.compare_digest(canonical(obj), canonical(expected)):
                return expected
        except (OSError, ValueError, TypeError, AttributeError, KeyError, RecursionError):
            pass
        return None

    def _index_mac(self, payload: bytes) -> bytes:
        # A metadata memo is never evidence of a pass. Separate its MAC domain
        # and restrict inode-based identities to the host that observed them.
        prefix = canonical(["pl-stock-imports/1", STOCK_COMMIT, os.uname().nodename])
        return hmac.digest(self._key, prefix + b"\0" + payload, "sha256")

    def restore_imports(self, index: ImportIndex) -> None:
        if self.directory is None:
            return
        try:
            with (self.directory / ".imports-v1").open("rb") as f:
                mac, raw = f.read(32), f.read(64 << 20)
            if hmac.compare_digest(mac, self._index_mac(raw)):
                files, edges = json.loads(raw)
                index.artifacts.restore(files)
                index.edges.update((tuple(k), v) for k, v in edges)
        except (OSError, ValueError, TypeError, RecursionError):
            pass  # Missing, old or damaged memo. Rehash and reparse.

    def save_imports(self, index: ImportIndex) -> None:
        if self.directory is None or not index.artifacts.dirty:
            return
        try:
            raw = canonical([index.artifacts.observations(), list(index.edges.items())])
            if len(raw) <= 64 << 20:
                _atomic_write(self.directory / ".imports-v1", self._index_mac(raw) + raw)
                index.artifacts.dirty = False
        except OSError:
            pass  # Optional speedup. Receipt publication is independently required.


def _atomic_write(path: Path, raw: bytes) -> None:
    path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(raw)
            f.close()
            tmp.replace(path)
        finally:
            tmp.unlink(missing_ok=True)


def _version(s: os.stat_result) -> tuple[int, ...]:
    if not stat.S_ISREG(s.st_mode):
        raise ValueError("expected regular input")
    return s.st_dev, s.st_ino, s.st_size, s.st_mode, s.st_mtime_ns, s.st_ctime_ns


class FileHashes:
    """Always observe live identity, including ctime, before reusing a digest."""

    def __init__(self):
        self._hashes = {}
        self._restored = {}
        self.dirty = False

    def restore(self, entries: list) -> None:
        self._restored = {tuple(k): v for k, v in entries}

    def observations(self) -> list:
        # Do not keep obsolete stat tuples across successive publications.
        return sorted(self._hashes.items())

    def file(self, path: Path) -> str:
        version = _version(path.stat())
        if version not in self._hashes:
            if version in self._restored:
                self._hashes[version] = self._restored[version]
                return self._hashes[version]
            with path.open("rb") as stream:
                if _version(os.fstat(stream.fileno())) != version:
                    raise ValueError("file replaced before hash")
                value = hashlib.file_digest(stream, "sha256").hexdigest()
                if _version(os.fstat(stream.fileno())) != version or _version(path.stat()) != version:
                    raise ValueError("file changed during hash")
            self._hashes[version] = value
            self.dirty = True
        return self._hashes[version]


@dataclass(frozen=True)
class Snapshot:
    module: str
    setup_digest: str
    closure_digest: str
    # Hash per module retains the binding between the name and all its parts.
    modules: dict[str, str]
    native: str


class ImportIndex:
    """Traverse the actual parsed header and compiled import edges, including Init.

    Ask the metadata frontend once per new header and batched frontier of
    unseen artifact chains. Never infer edges from source text or a receipt.
    """

    def __init__(self, cwd: Path, search: Iterable[Path], request: Callable[..., Any]):
        self.cwd, self.search, self.request = cwd, tuple(search), request
        self.files = FileHashes()
        # Source bytes, setup, options, observed files and native libraries
        # never share the persistent cache of compiled import artifacts.
        self.artifacts = FileHashes()
        self.edges: dict[tuple[str, ...], list] = {}
        self._headers = {}
        self.resolved: dict[str, tuple[list[str], list[list[Path]]]] = {}
        self.explicit_packages: set[str] = set()

    def _chains(self, name: str, parts: list[str], arts: Json, roots: dict) -> list[list[Path]]:
        if not parts or any(p in ("", ".", "..") or "/" in p for p in parts):
            raise ValueError(f"invalid module path for {name}")
        if name in arts:
            chains = arts[name]
            if not chains or not chains[0] or len(chains) > 2:
                raise ValueError(f"incomplete import artifacts for {name}")
            return [[self.cwd / part for part in chain] for chain in chains if chain]
        # Lean.SearchPath.findRootWithExt picks the first *package* match.
        pkg = parts[0]
        if pkg not in roots:
            roots[pkg] = next((base for base in self.search if (base / pkg).is_dir()
                               or (base / (pkg + ".olean")).exists()), None)
        if roots[pkg] is None:
            raise ValueError(f"unresolved module {name}")
        base = roots[pkg].joinpath(*parts)
        obj, server, private, sig, ir = [Path(str(base) + ext) for ext in
                                        (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")]
        chains = [[obj]]
        if server.exists() or private.exists():
            chains[0].extend([server, private])
        if sig.exists() or ir.exists():
            chains.append([sig, ir])
        return chains

    def snapshot(self, source: Path, data: bytes, setup: Path,
                 extra: Iterable[Path] = ()) -> Snapshot:
        raw = self.files.file(setup)
        # A compact PaperLean setup can reference mutable side files. Expand
        # it in the producing environment on every observation.
        tag = str(source), sha256_bytes(data), str(setup), raw
        header = self._headers.get(tag)
        if header is None:
            header = self.request("header", file=str(source), text=data.decode(), setup=str(setup))
            if setup.suffix == ".json":
                self._headers[tag] = header
        config = header["setup"]
        arts = config["importArts"]
        native = [p["path"] if isinstance(p, dict) else p for p in config["plugins"]]
        native.extend(config["dynlibs"])
        libs = digest([(p, self.files.file(self.cwd / p)) for p in native])
        observed = [(str(p), self.files.file(self.cwd / p)) for p in extra]
        config_hash = digest([raw, config, libs, observed])
        frontier = header["roots"]
        seen, roots, resolved = {}, {}, {}
        cold = not self.edges
        with ThreadPoolExecutor(max_workers=8) as pool:
            while frontier:
                new, missing = {}, {}
                for name, parts in frontier:
                    if name not in seen and name not in new:
                        new[name] = self._chains(name, parts, arts, roots)
                        resolved[name] = (parts, new[name])
                        if not str(new[name][0][0]).endswith(".olean"):
                            raise ValueError(f"missing object for {name}")

                def entries(chains):
                    return [(tuple(map(str, c)), tuple(map(self.artifacts.file, c))) for c in chains]

                # Parallelize cold reads only. Ordered maps keep the closure
                # and metadata protocol independent of task completion order.
                mapper = pool.map if cold and len(new) > 1 else map
                batches = list(mapper(entries, new.values()))
                for batch in batches:
                    for paths, hashes in batch:
                        if hashes not in self.edges:
                            missing[hashes] = paths
                if missing:
                    deps = self.request("edges", chains=list(missing.values()))
                    if len(deps) != len(missing):
                        raise ValueError("incomplete import metadata")
                    for (hashes, paths), refs in zip(missing.items(), deps):
                        if hashes != tuple(self.artifacts.file(Path(p)) for p in paths):
                            raise ValueError("artifact changed while reading edges")
                        self.edges[hashes] = refs
                frontier = []
                for name, batch in zip(new, batches):
                    refs = [r for _, hashes in batch for r in self.edges[hashes]]
                    seen[name] = digest([batch, refs])
                    frontier.extend(refs)
        if self.files.file(setup) != raw:
            raise ValueError("setup changed during resolution")
        self.resolved = resolved
        self.explicit_packages = {parts[0] for name, (parts, _) in resolved.items() if name in arts}
        return Snapshot(config["name"], config_hash, digest([header["roots"], seen]), seen, libs)


def compiler_args(args: Iterable[str]) -> tuple[str, ...]:
    """Allow option assignments and diagnostic selectors, never alternate drivers."""
    args = tuple(args)
    if any(type(a) is not str or not re.fullmatch(r"(?:-D[^=\s]+=.+|-E\S+|--error=\S+)", a)
           for a in args):
        raise ValueError("unsupported compiler arguments")
    return args


class StockVerifier:
    """Independent native CLI. The metadata worker never confers a verdict."""

    def __init__(self, binary: Path, cwd: Path, scratch: Path, *,
                 lean_path: Iterable[Path] = (), receipts: ReceiptStore | None = None,
                 timeout: float = 600):
        self.cwd, self.scratch = cwd.resolve(strict=True), scratch.resolve(strict=True)
        self.binary = binary.resolve(strict=True)
        self.receipts = receipts if receipts is not None else ReceiptStore()
        if not math.isfinite(timeout) or timeout <= 0:
            raise ValueError("invalid Stock timeout")
        self.timeout = timeout
        self.gate: KernelGate | None = None
        self.context_digest = ""
        self.expected_closure_digest: str | None = None
        self.expected_setup_digest: str | None = None
        self.calls = 0
        root = self.binary.parent.parent
        lock = json.loads(DEFAULT_LOCK_PATH.read_bytes())
        if (self.binary != root / "bin/lean" or lock["stock_lean_version"] != STOCK_VERSION
                or lock["stock_git_commit"] != STOCK_COMMIT
                or any(c in str(root) for c in (":", ";", "$"))
                or lock["format"] != "pl-compiler-lock/1"):
            raise ValueError("unrecognized Stock installation")
        self.commit = lock["stock_git_commit"]
        # The release's three empty ABI shims are identical on both sides.
        self.pins = {p: lock["files"][p]["stock_sha256"] if p in lock["files"] else pin
                     for p, pin in cli._PAPERLEAN_RELEASE.items()}
        self._compiler_files = FileHashes()
        self._validate_binary()
        search = tuple(self.cwd / p for p in lean_path)
        if any(os.pathsep in str(p) for p in search):
            raise ValueError("ambiguous Stock import path")
        self.env = dict(PATH=str(root / "bin") + os.pathsep + os.defpath,
                        LEAN_SYSROOT=str(root), LD_LIBRARY_PATH=str(root / "lib/lean"),
                        LEAN_PATH=os.pathsep.join(map(str, search)), LC_ALL="C.UTF-8")
        threads = os.environ.get("LEAN_NUM_THREADS", "")
        if re.fullmatch(r"[0-9]{1,10}", threads) and int(threads) < (1 << 31):
            self.env["LEAN_NUM_THREADS"] = threads
        self.diagnostics: list[Json] = []
        probe = subprocess.run([self.binary, "--githash"], cwd=self.cwd, env=self.env,
                               capture_output=True, check=True, timeout=timeout)
        if probe.stdout.decode().strip() != self.commit:
            raise ValueError("wrong Stock toolchain commit")
        from .dataflow_v3 import BatchFrontend
        self.worker = BatchFrontend(self.binary, self.cwd, self.scratch, self.env,
                                    metadata_only=True, timeout=timeout, verifier=self)
        self.index = self.worker.index
        self.receipts.restore_imports(self.index)

    def _validate_binary(self):
        for rel, pin in self.pins.items():
            p = self.binary.parent.parent / rel
            if p.resolve(strict=True) != p or self._compiler_files.file(p) != pin:
                raise ValueError(f"Stock release fingerprint mismatch for {rel}")

    def close(self):
        self.worker.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()

    def receipt(self, key: StockKey | Json) -> Json:
        return self.receipts.authenticated(StockKey(**key) if isinstance(key, dict) else key)

    def _compile(self, path: Path, setup: Path, args: tuple[str, ...],
                 data: bytes, candidate: bool = False) -> tuple[str, str]:
        args = compiler_args(args)
        path, setup = self.cwd / path, self.cwd / setup
        self._validate_binary()
        self.calls += 1
        with tempfile.TemporaryDirectory(dir=self.scratch) as work:
            output = Path(work) / "verified.olean"
            # Lean uses the original filename for source locations and relative
            # data paths. Feed both pre- and post-images from immutable memory.
            def compile_stock():
                return subprocess.run([self.binary, *args, "--setup", setup, "--json", "-o", output,
                                       "--stdin", path], cwd=self.cwd, env=self.env, input=data,
                                      capture_output=True, timeout=self.timeout)

            proc = (self.gate.compile(data, output, candidate, compile_stock)
                    if self.gate else compile_stock())
            text = (proc.stdout + b"\n" + proc.stderr).decode()
            errors = cli._parse_paperlean_json_errors(text)
            self.diagnostics = errors
            if "PANIC at " in text:
                return "unknown", "Stock panic"
            if proc.returncode == 0 and not errors and output.is_file() and output.stat().st_size:
                return "pass", ""
            if proc.returncode == 1 and errors:
                return "fail", str(errors[0])[:1000]
            return "unknown", f"Stock exit {proc.returncode}, no conclusive verdict: {text[:500]}"

    def verify(self, source: Path, setup: Path, *, expected: bytes | None = None,
               lean_args: tuple[str, ...] = (), weak_lean_args: tuple[str, ...] = (),
               observed: tuple[Path, ...] = (), candidate: bytes | None = None,
               generation: StockKey | None = None) -> Verdict:
        """Always reobserve before admitting a hit or signing a successful run."""
        self.diagnostics = []
        status = "unavailable"
        try:
            source, setup = self.cwd / source, self.cwd / setup
            original = source.read_bytes()
            if expected is not None and original != expected:
                raise ValueError("verification input differs from scheduled bytes")
            data = original if candidate is None else candidate
            args = compiler_args(weak_lean_args + lean_args)

            def observe() -> StockKey:
                self._validate_binary()
                snap = self.index.snapshot(source, data, setup, observed)
                if self.index.files.file(source) != sha256_bytes(original):
                    raise ValueError("source changed during verification")
                if (self.expected_closure_digest is not None
                        and self.expected_closure_digest != snap.closure_digest):
                    raise ValueError("Stock import closure differs from scheduled digest")
                # Setup content, its effective configuration and every resolved
                # artifact are bound. A scratch setup filename is not a compiler
                # option. Post-image receipts must survive atomic publication.
                config = digest(["paperlean-stock-v3/1", STOCK_VERSION, self.pins, self.env,
                                 str(self.cwd), str(source), snap.setup_digest, weak_lean_args,
                                 lean_args, self.context_digest])
                return StockKey(sha256_bytes(data), self.commit, config, snap.closure_digest)

            before = observe()
            if (self.expected_setup_digest is not None and
                    self.expected_setup_digest != before.lean_options_and_setup_digest):
                raise ValueError("Stock setup differs from scheduled digest")
            if generation is not None and replace(before, source_sha256=sha256_bytes(original)) != generation:
                raise ValueError("Stock inputs changed since original rejection")
            status = self.receipts.lookup(before)
            # Repaired bytes always require fresh object-level comparisons.
            reuse = status == "hit" and (self.gate is None or
                                         (candidate is None and self.gate.reuse(before)))
            if reuse:
                result, detail = "pass", ""
            else:
                result, detail = self._compile(source, setup, args, data, candidate is not None)
            if before != observe():
                raise ValueError("Stock inputs changed during verification")
            if result == "pass":
                # A Stock pass can feed stage two without being admissible
                # for publication. Never sign that intermediate image.
                if not reuse and (self.gate is None or self.gate.accept(before)):
                    self.receipts._publish_pass(before)
                self.receipts.save_imports(self.index)
            if reuse:
                return Verdict("pass", "receipt", status, before)
            return Verdict(result, "fresh", status, before, detail)
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError,
                KeyError, TypeError, IndexError, RecursionError) as exc:
            return Verdict("unknown", "unverified", status, detail=str(exc))
