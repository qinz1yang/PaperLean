"""Read the compiler evidence and check both directions of its rule graph.

The JSON file is the only source of rule definitions. Loading it does not
import a compiler, inspect a project, or authorize an edit.
"""
from __future__ import annotations

from collections import defaultdict
import json
from pathlib import Path, PurePosixPath
import re
from typing import Any

CATALOG_PATH = Path(__file__).resolve().parents[2] / "spec" / "compiler_diff_catalog.json"
CATEGORIES = frozenset({"ELAB", "TC", "DEFEQ_WHNF", "HEARTBEAT", "LINTER", "CACHE", "ENV_RUNTIME"})
AUTO = "auto_reifiable"
SPEED = "compile_speed_only_no_source_impact"
BOUNDARY = "non_invertible_boundary"
DISPOSITIONS = frozenset({AUTO, SPEED, BOUNDARY})
Catalog = dict[str, Any]


def _require(condition: object, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _check_evidence(entry: Catalog) -> None:
    key = entry["diff_id"]
    category = entry["category"]
    _require(category in CATEGORIES and re.fullmatch(rf"DIFF-{category}-[0-9]{{3}}", key), key)
    path = PurePosixPath(entry["file"])
    _require(path.parts and not path.is_absolute() and ".." not in path.parts
             and str(path) == entry["file"], key)
    for field in ("semantic_or_cost_change", "extractable_ir_witness"):
        _require(isinstance(entry[field], str) and entry[field].strip(), key)
    _require(entry["change"] in {"A", "M"}, key)
    _require(entry["paperlean_sha256"] != entry["stock_sha256"], key)
    for side in ("stock", "paperlean"):
        digest = entry[side + "_sha256"]
        ranges = entry[side + "_lines"]
        _require(isinstance(ranges, list), key)
        if side == "stock" and entry["change"] == "A":
            _require(digest is None and not ranges, key)
        else:
            _require(isinstance(digest, str) and re.fullmatch("[0-9a-f]{64}", digest), key)
        previous = 0
        for first, last in ranges:
            _require(type(first) is int and type(last) is int and previous < first <= last, key)
            previous = last
    _require(entry["stock_lines"] or entry["paperlean_lines"], key)


def validate_catalog(catalog: Catalog) -> None:
    """Reject missing, duplicate, dangling or inconsistent evidence links."""
    _require(catalog["format"] == "pl-compiler-diff/1", "Unknown catalog format")
    rules, boundaries = catalog["rules"], catalog["boundaries"]
    links: dict[str, list[str]] = defaultdict(list)
    reverse: dict[str, list[str]] = defaultdict(list)
    seen_ids, seen_files = set(), set()
    for entry in catalog["entries"]:
        _check_evidence(entry)
        key, file = entry["diff_id"], entry["file"]
        _require(key not in seen_ids and file not in seen_files, f"Duplicate evidence {key}")
        seen_ids.add(key)
        seen_files.add(file)
        disposition = entry["disposition"]
        _require(disposition in DISPOSITIONS, key)
        _require(("rule_id" in entry) == (disposition == AUTO), key)
        for field in ("boundary_id", "diag_code"):
            _require((field in entry) == (disposition == BOUNDARY), key)
        if disposition == AUTO:
            rule_id = entry["rule_id"]
            _require(rule_id in rules, key)
            links[rule_id].append(key)
            for field in ("algorithm", "counterexample_or_guard", "regression_test_ids"):
                _require(entry[field] and entry[field] == rules[rule_id][field], key)
        elif disposition == BOUNDARY:
            boundary = entry["boundary_id"]
            _require(boundary in boundaries, key)
            links[boundary].append(key)
            spec = boundaries[boundary]
            _require(entry["diag_code"] == spec["diag_code"] == "DIAG-" + boundary, key)
            _require(spec["reason"] and entry["non_invertibility_reason"] == spec["reason"], key)
            _require(spec["condition"] and entry["boundary_condition"] == spec["condition"], key)
    _require({e["category"] for e in catalog["entries"]} == CATEGORIES, "Incomplete taxonomy")
    _require(not seen_files.intersection(catalog["controls"]), "Controls cannot be deltas")
    for ident, info in rules.items():
        _require(re.fullmatch(r"RULE-(TC|ELAB|HB|LINT|DEFEQ)-[0-9]{3}", ident), ident)
        _require(links[ident] and sorted(info["diff_ids"]) == sorted(links[ident]), ident)
        tests = info["regression_test_ids"]
        _require(isinstance(tests, list) and tests and len(set(tests)) == len(tests), ident)
        for test in tests:
            _require(re.fullmatch(r"test_\w+", test), ident)
            reverse[test].append(ident)
    for ident, info in boundaries.items():
        _require(re.fullmatch(r"BOUNDARY-[0-9]{3}", ident), ident)
        _require(links[ident] and sorted(info["diff_ids"]) == sorted(links[ident]), ident)
    _require(catalog["tests"] == {k: sorted(v) for k, v in reverse.items()}, "Broken test index")


def load_catalog(path: str | Path = CATALOG_PATH) -> Catalog:
    data = json.loads(Path(path).read_bytes())
    try:
        validate_catalog(data)
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError("Malformed compiler differential catalog") from exc
    return data


def boundary_diagnostic(boundary_id: str, *, file: str, decl: str | None, line: int,
                        col: int, span: list[int], trigger_kind: str, reason: str) -> Catalog:
    """Build an uncovered_or_boundary_items record. Unknown IDs are errors."""
    spec = BOUNDARIES[boundary_id]
    return dict(file=file, decl=decl, line=line, col=col, span=span, trigger_kind=trigger_kind,
                boundary_id=boundary_id, diag_code=spec["diag_code"], reason=reason or spec["reason"])


CATALOG = load_catalog()
ENTRIES = tuple(CATALOG["entries"])
DIFFS = {entry["diff_id"]: entry for entry in ENTRIES}
RULES = CATALOG["rules"]
RULE_IDS = tuple(sorted(RULES))
TEST_TO_RULES = CATALOG["tests"]
BOUNDARIES = CATALOG["boundaries"]
