"""Real-tool smoke, isolation and startup check. Run with RUNTIME STOCK_LEAN_ROOT."""

import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter


def smoke(runtime: Path, stock: Path, cwd: Path):
    paper = runtime / "shared/lean"
    metadata = paper / "lib/paperlean-v3/extractors/pl-stock-metadata"
    tools = [paper / "bin" / name for name in (
        "pl-extract-info", "pl-export-proof-dag", "pl-batch-worker", "pl-import-closure",
        "pl-analyze-nanoda")]
    explicit, dag, batch, closure, analyzer = tools

    def run(tool, *args, env=None, stdin="", ok=True):
        root = stock if tool == metadata or tool.is_relative_to(stock) else paper
        child = dict(PATH=os.defpath, LEAN_SYSROOT=str(root), LD_LIBRARY_PATH=str(root / "lib/lean"))
        child.update(env or {})
        start = perf_counter()
        proc = subprocess.run([tool, *args], env=child, cwd=cwd, input=stdin, capture_output=True,
                              text=True, timeout=180)
        elapsed = round(1000 * (perf_counter() - start), 2)
        if (proc.returncode == 0) != ok or "PANIC at " in proc.stderr:
            raise RuntimeError(f"{tool.name} exited {proc.returncode}: {proc.stderr[-2000:]}")
        return elapsed, proc.stdout

    def requests(tool, *rows):
        elapsed, stdout = run(tool, stdin="".join(json.dumps(row) + "\n" for row in rows))
        replies = [json.loads(line[9:]) for line in stdout.splitlines() if line.startswith("PL_BATCH ")]
        assert len(replies) == len(rows)
        return elapsed, replies

    startup = {}
    for tool in [*tools, metadata]:
        with tool.open("rb") as stream:
            assert stream.read(4) == b"\x7fELF"
        startup[tool.name] = median(run(tool, "--help")[0] for _ in range(5))

    source = cwd / "Probe.lean"
    setup = source.with_suffix(".setup.json")
    obj = source.with_suffix(".olean")
    text = ("-- π\r\nnamespace Probe\r\n"
            "theorem skipMe : True := by trivial\r\n"
            "theorem chosen (α : Type) (x : α) : x = x := by rfl\r\nend Probe\r\n")
    source.write_bytes(text.encode())
    setup.write_text(json.dumps(dict(name=source.stem, isModule=False, importArts={}, plugins=[],
                                     dynlibs=[], options={})))
    original = source.stat()
    selection = "Probe.chosen"
    inputs = (setup, source)
    timings = {}
    timings[explicit.name], _ = run(explicit, *inputs, "explicit.json", env={"PL_ADAPTER_OLEAN": str(obj)})
    assert obj.stat().st_size > 0
    args = (*inputs, "dag.json", "--only-decls", selection)
    timings[dag.name], _ = run(dag, *args)
    dag_bytes = (cwd / "dag.json").read_bytes()
    run(dag, "--only-decls", selection, *inputs, "again.json")
    assert (cwd / "again.json").read_bytes() == dag_bytes
    run(dag, *inputs, "bad.json", "--only-decls", "Probe.absent", ok=False)
    assert not (cwd / "bad.json").exists()
    ir, scoped = json.loads((cwd / "explicit.json").read_bytes()), json.loads(dag_bytes)
    assert [d["name"] for d in ir["declarations"]] == ["Probe.skipMe", selection]
    assert [d["name"] for d in scoped["declarations"]] == [selection]
    assert scoped["declarations"][0]["replay_verified"]
    for blob in (ir, scoped):
        assert blob["source_sha256"] == hashlib.sha256(text.encode()).hexdigest()
        assert blob["byte_coordinates"] == "lean-crlfToLf-utf8/1"
        start, stop = blob["declarations"][-1]["proof_span"]
        assert text.replace("\r\n", "\n").encode()[start:stop] == b"by rfl"

    header = dict(op="header", file=source.name, setup=setup.name, text=text)
    extract = dict(header, op="extract", token="probe", generation="sample", heartbeatDecls=[selection])
    export = dict(op="dag", token="probe", decls=[selection], all=False)
    timings[batch.name], replies = requests(batch, extract, export, dict(export, token="stale"),
                                           dict(extract, text=text.replace("by rfl", "by exact False.elim")))
    assert replies[0]["result"]["ok"] and len(replies[0]["result"]["declarations"]) == 2
    assert replies[1]["result"] == scoped["declarations"]
    assert "error" in replies[2] and not replies[3]["result"]["ok"]
    timings[closure.name], _ = run(closure, *inputs, "graph.json")
    graph = json.loads((cwd / "graph.json").read_bytes())
    assert "Init" in graph["imports"] and len(graph["modules"]) > 1
    assert all(Path(p).is_relative_to(paper) for m in graph["modules"].values() for p in m["files"])

    # Exercise the private sidecar of a Stock module with a staged filename.
    # The source's module is absent from the search path.
    fixture = Path(__file__).resolve().parents[1] / "tests/dual_kernel/Look.lean"
    hidden = cwd / "Hidden.lean"
    hidden.write_bytes(b"module\n" + fixture.read_bytes())
    staged = cwd / "verified.olean"
    run(stock / "bin/lean", "-o", staged, hidden)
    args = ("--object", staged, "-", "Hidden")
    stock_env = dict(LEAN_SYSROOT=str(stock))
    timings[analyzer.name], stdout = run(analyzer, *args, env=stock_env)
    row = json.loads(stdout)
    assert row["module"] == "Hidden" and not row["holes"]
    site, = row["hits"]
    assert site["decl"].endswith(".Sheets.synced") and site["kind"] == "direct"
    assert site["op"] == "Sheets.prepare"
    staged.with_suffix(".olean.private").unlink()
    run(analyzer, *args, env=stock_env, ok=False)

    # Only the import with a different binder on the same open lambda
    # can change its serialized representation when exported first.
    def context_probe(name, binder, body):
        probe = cwd / (name + ".lean")
        probe.write_text(f"def {name} (n : Nat) := [1, 2].map (fun {binder} => {body})\n")
        artifact = probe.with_suffix(".olean")
        run(stock / "bin/lean", "-o", artifact, probe)
        return str(artifact)

    original_obj = context_probe("LocalMap", "i", "n + i")
    imports = [context_probe("Renamed", "k", "n + k"),
               context_probe("Same", "i", "n + i"),
               context_probe("Other", "k", "n * k")]
    reader = paper / "bin/pl-verify-decls"
    _, stdout = run(reader, "--context-roots", original_obj, stdin=json.dumps(imports))
    assert json.loads(stdout) == ["Renamed"]

    base = str(stock / "lib/lean/Init.olean")
    edges = dict(op="edges", chains=[[base, base + ".server", base + ".private"]])
    timings[metadata.name], replies = requests(metadata, header, edges, extract)
    assert replies[0]["result"]["roots"][0][0] == "Init"
    assert replies[1]["result"][0] and "error" in replies[2]
    assert source.read_bytes() == text.encode()
    assert source.stat().st_mtime_ns == original.st_mtime_ns and source.stat().st_ino == original.st_ino
    return dict(median_help_ms=startup, operation_ms=timings, modules=len(graph["modules"]),
                selected=len(scoped["declarations"]), repeated_dag_identical=True, source_untouched=True)


if __name__ == "__main__":
    runtime, stock = (Path(p).resolve(strict=True) for p in sys.argv[1:])
    with tempfile.TemporaryDirectory(dir=runtime / ".extractor-build") as directory:
        print(json.dumps(smoke(runtime, stock, Path(directory)), sort_keys=True))
