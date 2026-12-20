"""Offline, read-only drift check for the deployed compiler pair and its catalog."""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
from typing import Any, Iterable

SPEC_DIR = Path(__file__).resolve().parents[2] / "spec"
SUPPORTED_PAPERLEAN_VERSIONS = ("0.2.6", "0.2.7", "0.2.8")
DEFAULT_LOCK_PATH = SPEC_DIR / "compiler_lock_v0.2.8_lean4.36.0.json"
_BASE_CATALOG_LOCK = "compiler_lock_v0.2.6_lean4.36.0.json"
_CATALOG = "compiler_diff_catalog.json"
_NATIVE_DIRS = ("kernel", "library", "runtime", "util", "paperlean", "include", "initialize", "shell")
_SIDES = ("paperlean", "stock")
_COMPONENTS = {"lean", "header", "runtime", "native", "binary", "plugin"}


def _digest(path: Path) -> str:
    with path.open("rb") as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def _sysroot(path: str | Path) -> Path:
    root = Path(path).expanduser()
    if root.parts[-2:] == ("src", "lean"):
        root = root.parent.parent
    elif (root / "shared/lean/src/lean").is_dir():
        root = root / "shared/lean"
    return root.resolve()


def _native_root(side: str) -> Path | None:
    name = "PAPERLEAN_GIT_SRC" if side == "paperlean" else "STOCK_LEAN_GIT_SRC"
    value = os.getenv(name)
    if not value:
        return None
    path = Path(value).expanduser().resolve()
    return path.parent if path.name == "src" else path


def _read_lock(path: Path) -> dict[str, Any]:
    lock = json.loads(path.read_bytes())
    if not isinstance(lock, dict) or lock.get("format") != "pl-compiler-lock/1":
        raise ValueError("Unknown compiler lock format")
    if lock.get("paperlean_version") not in SUPPORTED_PAPERLEAN_VERSIONS:
        raise ValueError(f"Unsupported PaperLean version: {lock.get('paperlean_version')}")
    pins = lock.get("files")
    if not isinstance(pins, dict) or not pins:
        raise ValueError("Missing compiler inventory")
    for name, pin in pins.items():
        logical = PurePosixPath(name)
        if (not logical.parts or logical.is_absolute() or ".." in logical.parts
                or str(logical) != name or not isinstance(pin, dict)
                or pin.get("component") not in _COMPONENTS):
            raise ValueError("Invalid compiler inventory entry")
        for side in _SIDES:
            value = pin.get(side + "_sha256", "")
            if value is not None and not (isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)):
                raise ValueError(f"Invalid compiler digest for {name}")
        if not (pin["paperlean_sha256"] or pin["stock_sha256"]):
            raise ValueError(f"Missing compiler digests for {name}")
    return lock


def _catalog_coverage(lock: dict[str, Any], path: Path) -> tuple[set[str], set[str]]:
    """Bind the evidence to the lock, including paths and the *two* source hashes."""
    pins = lock["files"]
    needed = _differentials(pins)
    try:
        raw = path.read_bytes()
        catalog = json.loads(raw)
        if lock.get("paperlean_version") in ("0.2.7", "0.2.8") and catalog.get("paperlean_version") == "0.2.6":
            base_lock = _read_lock(path.with_name(_BASE_CATALOG_LOCK))
            _, base_invalid = _catalog_coverage(base_lock, path)
            valid = (not base_invalid
                     and hashlib.sha256(raw).hexdigest() == lock.get("catalog_sha256")
                     and lock.get("stock_lean_version") == catalog.get("stock_lean_version")
                     and lock.get("stock_git_commit") == catalog.get("stock_git_commit"))
            return (needed if valid else set()), (set() if valid else {_CATALOG})
        rows = catalog["entries"]
        covered = {e["file"] for e in rows if e["file"] in needed
                   and all(e[k] == v for k, v in pins[e["file"]].items())}
        inventory = json.dumps(pins, sort_keys=True, separators=(",", ":")).encode()
        valid = (hashlib.sha256(raw).hexdigest() == lock.get("catalog_sha256")
                 and hashlib.sha256(inventory).hexdigest() == catalog["inventory_sha256"]
                 and len(covered) == len(rows) and covered == needed
                 and all(catalog[k] == lock[k] for k in ("paperlean_version", "stock_lean_version",
                                                         "paperlean_git_commit", "stock_git_commit")))
    except (OSError, ValueError, KeyError, TypeError):
        return set(), {_CATALOG}
    return covered, set() if valid else {_CATALOG}


def _differentials(pins: dict[str, Any]) -> set[str]:
    return {p for p, v in pins.items() if v["component"] not in ("binary", "plugin")
            and v["paperlean_sha256"] != v["stock_sha256"]}


def _walk(root: Path, subdir: str) -> Iterable[tuple[str, Path]]:
    folder = root / subdir
    if not folder.exists():
        return

    def fail(exc: OSError) -> None:
        raise exc

    for base, dirs, names in os.walk(folder, onerror=fail):
        parent = Path(base)
        for directory in dirs:
            if (parent / directory).is_symlink():
                raise ValueError("Cannot certify a nested directory link in the compiler inventory")
        for name in names:
            path = parent / name
            yield path.relative_to(root).as_posix(), path


def _inventory(
    root: Path, side: str, native: Path | None, pins: dict[str, Any]
) -> dict[tuple[str, str], Path]:
    found: dict[tuple[str, str], Path] = {}

    def collect(kind: str, pairs: Iterable[tuple[str, Path]]) -> None:
        for name, path in pairs:
            found[kind, name] = path

    collect("lean", _walk(root / "src/lean", ""))
    collect("header", _walk(root, "include"))
    collect("binary", ((p, root / p) for p, v in pins.items() if v["component"] == "binary"))
    if side == "paperlean":
        runtime = Path(os.getenv("SEELE_RUNTIME") or root.parent.parent).expanduser()
        if any(v["component"] == "runtime" for v in pins.values()):
            collect("runtime", _walk(runtime, "sources"))
            found["runtime", "manifest.json"] = runtime / "manifest.json"
        if any(v["component"] == "plugin" for v in pins.values()):
            collect("plugin", ((p, runtime / p) for p, v in pins.items() if v["component"] == "plugin"))
    if native is not None:
        for folder in _NATIVE_DIRS:
            collect("native", _walk(native, "src/" + folder))
        found["native", "CMakeLists.txt"] = native / "CMakeLists.txt"
        src = native / "src"
        if src.is_dir():
            collect("native", (("src/" + p.name, p) for p in src.iterdir()
                               if p.is_file() and p.suffix != ".lean"))
    return found


def _read_file(path: Path) -> str:
    try:
        if not path.is_file():
            return "missing"
        return _digest(path)
    except OSError:
        return "unreadable"


def verify_compiler_lock(paperlean_root: str | Path, stock_lean_root: str | Path,
                         lock_path: str | Path = DEFAULT_LOCK_PATH) -> dict[str, Any]:
    """Compare complete installed trees, both ABI surfaces and the Seele bundle.

    Pass sysroots or their src/lean directories. SEELE_RUNTIME overrides bundle
    discovery. Optional PAPERLEAN_GIT_SRC and STOCK_LEAN_GIT_SRC enable native
    checkout verification independently. Stock source need never be fetched.
    New names are additions. Any change to a pinned name, including disappearance
    or divergence of a formerly identical pair, is a modification.
    """
    path = Path(lock_path)
    lock = _read_lock(path)
    pins = lock["files"]
    covered, modified = _catalog_coverage(lock, path.with_name(_CATALOG))
    added: set[str] = set()
    uncataloged = _differentials(pins) - covered
    checked = []
    changes: list[dict[str, str]] = []
    with ThreadPoolExecutor(max_workers=8) as pool:
        for side, root in zip(_SIDES, (paperlean_root, stock_lean_root)):
            native = _native_root(side)
            if native is not None:
                checked.append(side)
            expected = {(v["component"], p): v[side + "_sha256"] for p, v in pins.items()
                        if v[side + "_sha256"] is not None
                        and (v["component"] != "native" or native is not None)}
            found = _inventory(_sysroot(root), side, native, pins)
            actual = dict(zip(found, pool.map(_read_file, found.values())))
            for kind, name in sorted(expected.keys() | actual.keys()):
                before, after = expected.get((kind, name)), actual.get((kind, name))
                if before == after:
                    continue
                if before is None:
                    added.add(name)
                    status = "added"
                else:
                    modified.add(name)
                    status = "modified" if after else "missing"
                if after in ("missing", "unreadable"):
                    status = after
                if name not in covered or pins[name]["component"] != kind:
                    uncataloged.add(name)
                changes.append(dict(side=side, component=kind, file=name, status=status))
    return dict(matched=not (added or modified or uncataloged), added_diffs=sorted(added),
                modified_diffs=sorted(modified), uncataloged_files=sorted(uncataloged),
                changes=changes, native_sources_checked=checked)
