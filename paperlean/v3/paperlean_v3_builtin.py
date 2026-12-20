"""Built-in PaperLean V3 entry point shared by Lake and the worker."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "src"))
from pl_adapter import project_runner


def adapt(request: dict) -> dict:
    """Check a single module or a batch of completed build snapshots. Return a verified proposal without publishing it."""
    return project_runner.adapt(request, HERE.parent.parent)


def main() -> int:
    parser = argparse.ArgumentParser(prog="paperlean stock-adapt-v3", description=__doc__)
    selector = parser.add_mutually_exclusive_group(required=True)
    selector.add_argument("--request", help="JSON request file, or - for stdin")
    selector.add_argument("--source", help="source in the completed build")
    for name in ("project-root", "module", "setup", "olean", "heartbeats", "stock-lean-root",
                 "stock-cwd", "stock-setup", "lean-path", "stock-lean-path", "receipt-dir",
                 "receipt-key-file", "pre-sha256", "transitive-import-olean-closure-sha256",
                 "scratch-dir", "nanoda"):
        parser.add_argument("--" + name)
    parser.add_argument("--timeout-s", type=float)
    parser.add_argument("--check-nanoda", action="store_true", default=None)
    parser.add_argument("--nanoda-mode", choices=("auto_repair", "report_only", "off"))
    parser.add_argument("--max-workers", type=int)
    parser.add_argument("--lean-arg", dest="lean_args", action="append")
    parser.add_argument("--weak-lean-arg", dest="weak_lean_args", action="append")
    options = vars(parser.parse_args())
    path = options.pop("request")
    req = {key: value for key, value in options.items() if value is not None}
    try:
        if path is not None:
            obj = json.loads(sys.stdin.buffer.read() if path == "-" else Path(path).read_bytes())
            if not isinstance(obj, dict) or req.keys() & obj.keys():
                raise ValueError("expected a JSON object without conflicting command line options")
            req.update(obj)
        result = adapt(req)
    except (OSError, ValueError) as exc:
        result = dict(status="failed", stock_verified=False, source_modified=False,
                      nanoda_verified=False, dual_receipt=None,
                      diagnostics=[str(exc)], dag_calls=0, extract_calls=0, stock_calls=0,
                      applied_rules=[], nanoda_only_divergences=[], stock_receipt=None)
    print(json.dumps(result, ensure_ascii=True, sort_keys=True, separators=(",", ":")))
    return int(not result["stock_verified"])


if __name__ == "__main__":
    raise SystemExit(main())
