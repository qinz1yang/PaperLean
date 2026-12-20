"""Deterministic Proof-Term Reconstruction & Topological DAG Sharing Compressor (E2).

Consumes `pl-explicit-ir/1` and `pl-dag-ir/1` and rewrites eligible `proof_span`s
using either:
1. Topological `let _sK : (<TypeK>) := (<ValK>)` shared-DAG proof-term reconstruction
   where every `let`-bound node has `whnf_fixed_type == True` (so command linters never
   perform unbounded `Meta.whnf` on generated local binders) and either `refcount >= 2`
   or `is_context_alias == True`, or
2. Verified inner `by ...` or single-goal-closing subproof DAG replacement when whole-proof
   replay is unavailable or the result exceeds the byte budget.

Contains zero problem, module, declaration, or line-number special cases and zero
network or option-override constructs.
"""

from __future__ import annotations

from heapq import heapify, heappop, heappush
import re
from typing import Any

from pl_adapter.explicitizer import RULE_PRIORITY, candidate_key, resolve_overlaps, typed_reifications
from pl_adapter.ir import (
    ByteSpan,
    DAGDecl,
    ExplicitDecl,
    IRValidationError,
    InvariantViolationError,
    count_forbidden_constructs,
    tokenize_lean,
    validate_byte_span,
    validate_dag_ir,
    validate_explicit_ir,
    verify_adaptation_invariants,
)

SMALL_PROOF_BYTES = 4096
MAX_VERIFIED_BYTES = 262144
MAX_VERIFIED_SUBPROOF_BYTES = 65536
_IDENT_RE = re.compile(r"^_s\d+$")


# Each proof table owns its text cache. Many bindings have the same type, and
# topology and rendering need the very same spelling (including legacy fallback).
_SurfaceCache = dict[str, tuple[bool, frozenset[str]]]


def _inspect_surface(text: str, cache: _SurfaceCache) -> tuple[bool, frozenset[str]]:
    stripped = text.strip()
    if stripped in cache:
        return cache[stripped]
    toks = tokenize_lean(stripped)
    heads = frozenset(
        t.text.partition(".")[0] for t in toks if t.kind == "ident" and t.text.startswith("_s")
    )
    safe = (
        bool(stripped)
        and not any(bad in stripped for bad in ("✝", "⋯", "?m.", "?_", "_private.", "_fvar."))
        and not any(v > 0 for v in count_forbidden_constructs(toks).values())
        and not any(t.kind == "ident" and t.text == "set_option" for t in toks)
    )
    cache[stripped] = (safe, heads)
    return cache[stripped]


def _line_indent_at(source_bytes: bytes, byte_offset: int) -> str:
    line_start = source_bytes.rfind(b"\n", 0, byte_offset) + 1
    prefix = source_bytes[line_start:byte_offset].decode("utf-8", errors="replace")
    spaces = len(prefix) - len(prefix.lstrip(" "))
    return " " * max(spaces, 0)


def _is_whitespace_only_before(source_bytes: bytes, byte_offset: int) -> bool:
    line_start = source_bytes.rfind(b"\n", 0, byte_offset) + 1
    prefix = source_bytes[line_start:byte_offset]
    return all(b in (32, 9) for b in prefix)


def _compute_step_indent(source_bytes: bytes, decl_start: int, proof_start: int) -> str:
    decl_ind = _line_indent_at(source_bytes, decl_start)
    if _is_whitespace_only_before(source_bytes, proof_start):
        proof_ind = _line_indent_at(source_bytes, proof_start)
        base = proof_ind if len(proof_ind) > len(decl_ind) else decl_ind
        return base + "  "
    return decl_ind + "  "


def _indent_multiline(text: str, cont_indent: str) -> str:
    lines = text.split("\n")
    if len(lines) <= 1:
        return text
    return "\n".join(
        [lines[0]] + [(cont_indent + ln if ln else "") for ln in lines[1:]]
    )


def _surface_text(compact: Any, explicit: Any, cache: _SurfaceCache | None = None) -> str:
    """New IR stores the replayed spelling once. Also accept legacy dual spellings."""
    if cache is None:
        cache = {}
    for text in (compact, explicit):
        if isinstance(text, str) and _inspect_surface(text, cache)[0]:
            return text.strip()
    return ""


def _topological_order(
    raw_nodes: list[dict[str, Any]], cache: _SurfaceCache,
) -> list[dict[str, Any]] | None:
    """Topologically sort with the extractor's node IDs breaking every tie.

    Cross-check the printed type and value as well. Incomplete legacy edge
    lists must not generate a forward reference or a self-dependent binder.
    """
    indices: dict[int | str, int] = {}
    names: dict[str, int] = {}
    for idx, node in enumerate(raw_nodes):
        if not isinstance(node, dict):
            return None
        nid = node.get("id")
        if type(nid) not in (int, str) or nid in indices:
            return None
        indices[nid] = idx
        name = node.get("binder_name", f"_s{nid}")
        if not isinstance(name, str) or not _IDENT_RE.fullmatch(name) or name in names:
            return None
        names[name] = idx

    consumers: list[list[int]] = [[] for _ in raw_nodes]
    degree = []
    for idx, node in enumerate(raw_nodes):
        deps = node.get("deps", [])
        if not isinstance(deps, list):
            return None
        edges: set[int] = set()
        for dep in deps:
            if type(dep) not in (int, str) or dep not in indices:
                return None
            edges.add(indices[dep])
        values = (node.get("expr_pp"), node.get("pp_explicit"))
        value = _surface_text(*values, cache=cache) if any(isinstance(v, str) and "_s" in v for v in values) else ""
        for text in (node.get("type_pp"), value):
            if not isinstance(text, str) or "_s" not in text:
                continue
            _, heads = _inspect_surface(text, cache)
            edges.update(names[head] for head in heads if head in names)
        for parent in sorted(edges):
            consumers[parent].append(idx)
        degree.append(len(edges))

    def key(i: int) -> tuple[bool, int | str, int]:
        node_id = raw_nodes[i]["id"]
        return isinstance(node_id, str), node_id, i

    ready = [key(i) for i, count in enumerate(degree) if count == 0]
    heapify(ready)
    ordered = []
    while ready:
        _, _, idx = heappop(ready)
        ordered.append(raw_nodes[idx])
        for child in consumers[idx]:
            degree[child] -= 1
            if degree[child] == 0:
                heappush(ready, key(child))
    return ordered if len(ordered) == len(raw_nodes) else None


def _render_nodes_and_root(
    raw_nodes: list[dict[str, Any]],
    chosen_root: str,
    step_indent: str,
    *,
    strict_verified: bool,
) -> tuple[str | None, int]:
    """Deterministically build `by\\n  let _sK : (...) := (...)\\n  exact (...)`
    while strictly enforcing `whnf_fixed_type == True` on every emitted `let _sK`."""
    cache: _SurfaceCache = {}
    topo_nodes = _topological_order(raw_nodes, cache)
    if topo_nodes is None:
        return None, 0
    skipped: set[str] = set()
    cont_indent = step_indent + "  "
    let_lines: list[str] = []
    shared_emitted = 0

    for node in topo_nodes:
        bname = node.get("binder_name", f"_s{node['id']}")
        is_alias = node.get("is_context_alias") is True
        refcount = node.get("refcount", 1)
        if type(refcount) is not int or refcount < 1:
            return None, 0
        if node.get("whnf_fixed_type") is not True or (not is_alias and refcount < 2):
            if strict_verified:
                return None, 0
            skipped.add(bname)
            continue
        type_pp = _surface_text(node.get("type_pp"), None, cache)
        chosen_val = _surface_text(node.get("expr_pp"), node.get("pp_explicit"), cache)
        if not type_pp or not chosen_val:
            return None, 0
        val_ind = _indent_multiline(chosen_val, cont_indent)
        ty_ind = _indent_multiline(type_pp, cont_indent)
        let_lines.append(f"{step_indent}let {bname} : ({ty_ind}) := ({val_ind})")
        if not is_alias:
            shared_emitted += 1

    root_ind = _indent_multiline(chosen_root, cont_indent)
    if let_lines:
        body = "by\n" + "\n".join(let_lines) + f"\n{step_indent}exact ({root_ind})"
    else:
        body = f"by\n{step_indent}exact ({root_ind})"
    if skipped and any(t.text.partition(".")[0] in skipped for t in tokenize_lean(body)):
        return None, 0
    return body, shared_emitted


def _render_whole_dag_proof(
    dag_decl: DAGDecl,
    proof_size: int,
    decl_size: int,
    step_indent: str,
) -> tuple[str | None, int]:
    raw = dag_decl.raw
    if not raw.get("whole_proof_available", True) or raw.get("replay_verified") is False:
        return None, 0
    replay_verified = raw.get("replay_verified") is True

    chosen_root = _surface_text(raw.get("root_pp"), raw.get("root_explicit_pp"))
    if not chosen_root:
        return None, 0

    raw_nodes = raw.get("nodes") or []
    if not isinstance(raw_nodes, list):
        return None, 0

    body, shared_emitted = _render_nodes_and_root(
        raw_nodes,
        chosen_root,
        step_indent,
        strict_verified=replay_verified,
    )
    if body is None:
        return None, 0

    # A replay certificate covers the exact splice, including indentation.
    hint = raw.get("rendered_proof")
    if replay_verified and hint and hint != body:
        return None, 0

    # Use the same integer byte limits as the exporter, including for verified IR.
    limit = min(
        MAX_VERIFIED_BYTES,
        max(SMALL_PROOF_BYTES, 7 * proof_size // 2),
        proof_size + 2 * max(64, decl_size),
    )
    if len(body.encode("utf-8")) > limit:
        return None, 0
    return body, shared_emitted


def _render_subproof_replacements(
    dag_decl: DAGDecl,
    proof_span: ByteSpan,
    source_bytes: bytes,
    decl_size: int,
) -> tuple[bytes | None, int]:
    # When there is no whole proof, replay certificates belong to the inner
    # splices. Require every one of them below, including its exact rendering.
    if (dag_decl.raw.get("whole_proof_available") is not False
            and dag_decl.raw.get("replay_verified") is False):
        return None, 0
    raw_subs = dag_decl.raw.get("subproofs") or []
    if not isinstance(raw_subs, list) or not raw_subs:
        return None, 0

    candidates: list[tuple[ByteSpan, bytes, int]] = []
    for item in raw_subs:
        if not isinstance(item, dict) or item.get("safe") is not True:
            return None, 0
        try:
            sp = validate_byte_span(
                item.get("span"), field_name="subproof.span", max_byte=len(source_bytes)
            )
        except IRValidationError:
            return None, 0
        if not proof_span.contains(sp) or sp == proof_span or sp.length == 0:
            return None, 0

        if item.get("replay_verified") is not True:
            return None, 0
        sub_kind = str(item.get("kind") or "").strip()
        chosen = _surface_text(item.get("expr_pp"), item.get("explicit_pp"))
        if not chosen:
            return None, 0

        sub_nodes = item.get("nodes") or []
        if not isinstance(sub_nodes, list):
            return None, 0

        step_indent = _line_indent_at(source_bytes, sp.start) + "  "
        cont_indent = step_indent + "  "
        orig_slice = source_bytes[sp.start : sp.end].lstrip()
        is_by = sub_kind == "by_tactic" or (not sub_kind and orig_slice.startswith(b"by"))

        body, shared_cnt = _render_nodes_and_root(
            sub_nodes, chosen, step_indent, strict_verified=True
        )
        if body is None:
            return None, 0
        if is_by:
            repl = f"({body})"
        elif sub_kind == "closing_tactic":
            term = body if sub_nodes else _indent_multiline(chosen, cont_indent)
            repl = f"exact ({term})"
        else:
            return None, 0
        hint = item.get("rendered_replacement")
        if hint and hint != repl:
            return None, 0
        repl_bytes = repl.encode("utf-8")
        limit = min(MAX_VERIFIED_SUBPROOF_BYTES, max(SMALL_PROOF_BYTES, 7 * sp.length // 2))
        if len(repl_bytes) > limit:
            return None, 0
        candidates.append((sp, repl_bytes, shared_cnt))

    # The extractor replays the complete set. Reject overlap and excess
    # aggregate growth to preserve the exact verified splice.
    candidates.sort(key=lambda item: (item[0].start, item[0].end))
    growth = sum(len(data) - sp.length for sp, data, _ in candidates)
    if growth > min(2 * decl_size, max(128, decl_size // 2)):
        return None, 0

    out = bytearray()
    pos = proof_span.start
    total_shared = 0
    for sp, rbytes, scnt in candidates:
        if sp.start < pos:
            return None, 0
        out.extend(source_bytes[pos : sp.start])
        out.extend(rbytes)
        pos = sp.end
        total_shared += scnt
    out.extend(source_bytes[pos : proof_span.end])
    return bytes(out), total_shared


def _reified_bytes(decl: ExplicitDecl, source: bytes) -> int:
    """Charge multiline exact terms already present against the growth budget.

    The outer proof of an exact (by ... exact (...)) includes its descendants.
    Count it once. Use parsed tactic boundaries and a complete parenthesized
    argument so ordinary applications like exact (f x) (g y) do not qualify.
    """
    spans = sorted(
        (step.span for step in decl.tactic_steps if step.head_kind == "Lean.Parser.Tactic.exact"),
        key=lambda sp: (sp.start, -sp.end),
    )
    end = total = 0
    for span in spans:
        if span.start < end or not source.startswith(b"exact (", span.start, span.end):
            continue
        body = span.slice_bytes(source)
        if b"\n" not in body or not body.endswith(b")"):
            continue
        depth = 0
        for token in tokenize_lean(body.decode()):
            if token.text == "(":
                depth += 1
            elif token.text == ")":
                depth -= 1
                if depth == 0:
                    if token.end_byte == len(body):
                        total += span.length
                        end = span.end
                    break
    return total


def _dag_rules(decl: ExplicitDecl, sites: list[ByteSpan], shared_count: int) -> list[str]:
    """Attribute only the mechanisms witnessed by the actual splice set."""
    rules: set[str] = set()
    if any(site.contains(b.span) for b in decl.non_whnf_fixed_binders for site in sites):
        rules.add("RULE-LINT-001")
    if shared_count:
        rules.add("RULE-DEFEQ-001")
    costly_step = any(
        decl.hb_max > 0 and step.hb_delta / decl.hb_max >= 0.04
        and any(site.contains(step.span) for site in sites)
        for step in decl.tactic_steps
    )
    # Plain proof reification (no lifted binders or shared nodes) replaces
    # tactic elaboration with a replayed term, regardless of table size.
    if not rules or costly_step or decl.hb_ratio >= 0.04 or decl.hb_used >= 12000:
        rules.add("RULE-HB-001")
    return sorted(rules, key=RULE_PRIORITY.__getitem__)


def apply_dag_compressor(
    source: str,
    explicit_ir: dict[str, Any],
    dag_ir: dict[str, Any],
    *,
    decl_filter: set[str] | None = None,
) -> tuple[str, dict[str, Any]]:
    """Deterministically reconstruct shared-DAG proof terms inside eligible proof spans."""
    source_bytes = source.encode("utf-8")
    exp = validate_explicit_ir(explicit_ir, source_bytes=source_bytes, verify_source_hash=True)
    dag = validate_dag_ir(dag_ir, source_bytes=source_bytes, verify_source_hash=True)

    candidates: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []
    for d_decl in dag.declarations:
        if decl_filter is not None and d_decl.name not in decl_filter:
            continue
        e_decl = exp.by_name.get(d_decl.name)
        if not d_decl.has_proof or e_decl is None:
            continue
        proof_span = e_decl.proof_span
        if proof_span is None or proof_span.length == 0:
            continue
        orig_proof = proof_span.slice_bytes(source_bytes)
        decl_span = d_decl.decl_span or e_decl.decl_span
        coordinates_ok = (d_decl.proof_span in (None, proof_span) and decl_span.contains(proof_span))
        raw = d_decl.raw
        subs = raw.get("subproofs", [])
        instances, blocks = (typed_reifications(tokenize_lean(orig_proof.decode()), proof_span.start)
                             if b"letI" in orig_proof or b"_s" in orig_proof else ([], []))

        def record(
            kind: str, sites: list[ByteSpan], replacement: bytes | None, shared: int,
            reason: str = "unsafe_or_unrenderable_proof",
        ) -> None:
            # A rejected sharing attempt may have emitted zero nodes, but
            # its original repeated witnesses still identify the rule.
            attempted = shared
            if replacement is None:
                tables = subs if kind == "subproof_dag" else [raw]
                attempted = sum(
                    1 for table in tables if isinstance(table.get("nodes"), list)
                    for node in table["nodes"]
                    if isinstance(node, dict) and node.get("is_context_alias") is not True
                    and type(node.get("refcount")) is int and node["refcount"] >= 2
                )
            rules = _dag_rules(e_decl, sites, attempted)
            entry: dict[str, Any] = {
                "decl": d_decl.name, "kind": kind, "span": proof_span.to_list(),
                "site_spans": [site.to_list() for site in sites],
                "rule_id": rules[0], "rule_ids": rules,
                "orig_len": proof_span.length, "shared_node_count": shared,
                "status": "planned",
            }
            candidates.append(entry)
            if not coordinates_ok or replacement is None:
                entry.update(status="rejected", reason=reason if coordinates_ok else "invalid_proof_span")
                conflicts.append(entry)
            else:
                entry.update(
                    new_len=len(replacement),
                    replay_verified=kind == "subproof_dag" or raw.get("replay_verified") is True,
                    replay_hb_used=int(raw.get("replay_hb_used", 0) or 0),
                    pp_mode=str(raw.get("pp_mode") or ("subproof_dag" if kind == "subproof_dag" else "")),
                )
                if orig_proof == replacement:
                    entry["status"] = "already_explicit"
                elif any(block.contains(site) for block in blocks for site in sites):
                    entry.update(status="rejected", reason="preserve_typed_dag")
                    conflicts.append(entry)
                elif any(inst.overlaps(site) for inst in instances for site in sites):
                    entry.update(status="rejected", reason="preserve_typed_instance")
                    conflicts.append(entry)
                else:
                    entry["replacement"] = replacement.decode("utf-8")

        if raw.get("whole_proof_available", True) and (not subs or raw.get("root_pp")
                                                       or raw.get("root_explicit_pp")):
            step_indent = _compute_step_indent(source_bytes, decl_span.start, proof_span.start)
            whole, count = _render_whole_dag_proof(
                d_decl, proof_span.length, decl_span.length, step_indent
            )
            record("whole_dag_proof", [proof_span], whole.encode() if whole is not None else None, count)
        if subs:
            try:
                sites = sorted(validate_byte_span(
                    item.get("span"), field_name="subproof.span", max_byte=len(source_bytes)
                ) for item in subs)
            except IRValidationError:
                record("subproof_dag", [], None, 0, "invalid_subproof_span")
                continue
            if any(a.overlaps(b) for a, b in zip(sites, sites[1:])):
                # This certificate covers the whole set. Selecting a subset
                # would detach the emitted splice from its replay evidence.
                record("subproof_dag", sites, None, 0, "overlapping_subproof_certificate")
                continue
            sub, count = _render_subproof_replacements(
                d_decl, proof_span, source_bytes, decl_span.length
            )
            if sub is not None and len(sub) > proof_span.length:
                # Expanding a tactic must not replenish the same allowance on
                # every subsequent export. Preserve the atomic replay set.
                prior = _reified_bytes(e_decl, source_bytes)
                growth = len(sub) - proof_span.length
                if prior + growth > max(128, (decl_span.length - prior) // 2):
                    record("subproof_dag", sites, None, 0, "aggregate_reification_budget")
                    continue
            record("subproof_dag", sites, sub, count, "unsafe_or_unrenderable_subproof")

    candidates.sort(key=candidate_key)
    selected, discarded = resolve_overlaps([c for c in candidates if c["status"] == "planned"])
    conflicts.extend(discarded)
    accepted_edits: list[dict[str, Any]] = []
    cur_bytes = source_bytes
    # resolve_overlaps gives disjoint edits in source order. Validate the final
    # module once. On failure, isolate rejected edits in the original order.
    if len(selected) > 1:
        merged = bytearray()
        cursor = 0
        for entry in selected:
            start, end = entry["span"]
            merged.extend(source_bytes[cursor:start])
            merged.extend(entry["replacement"].encode("utf-8"))
            cursor = end
        merged.extend(source_bytes[cursor:])
        combined = bytes(merged)
        try:
            verify_adaptation_invariants(source_bytes, combined, explicit_ir=exp)
        except InvariantViolationError:
            pass
        else:
            cur_bytes = combined
            accepted_edits = [{**entry, "status": "applied"} for entry in selected]
            selected = []

    offset_shift = 0
    for entry in selected:
        start, end = entry["span"]
        trial_bytes = (cur_bytes[:start + offset_shift] + entry["replacement"].encode("utf-8")
                       + cur_bytes[end + offset_shift:])
        try:
            verify_adaptation_invariants(source_bytes, trial_bytes, explicit_ir=exp)
        except InvariantViolationError:
            entry.update(status="rejected", reason="invariant_violation")
            conflicts.append(entry)
            continue
        cur_bytes = trial_bytes
        offset_shift += entry["new_len"] - entry["orig_len"]
        accepted_edits.append({**entry, "status": "applied"})

    return cur_bytes.decode("utf-8"), {
        "candidate_sites": len(candidates),
        "transformed_sites": len(accepted_edits),
        "replay_verified_edits": sum(1 for e in accepted_edits if e["replay_verified"]),
        "total_shared_nodes": sum(e["shared_node_count"] for e in accepted_edits),
        "candidates": candidates,
        "conflicts": conflicts,
        "edits": accepted_edits,
    }
