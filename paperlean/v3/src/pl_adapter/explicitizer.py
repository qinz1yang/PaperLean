"""Deterministic InfoTree-driven Parameter, Hole & Instance Explicitizer (E1).

Consumes `pl-explicit-ir/1` and applies general, domain-independent source-level
explicitizations strictly within `proof_span`s:
1. Hoists `letI : (<ClassPP>) := (<InstPP>)` before tactic lines containing
   verified synthesized typeclass instances whose target mentions a local `let` binding.
2. Supplies verified explicit named implicit function arguments `(param := (<ValPP>))`
   on applications where higher-order function parameters were inferred over
   explicit lambda arguments.
3. Replaces verified, compact `_` term placeholders with `(<ExprPP>)` when non-overlapping
   and syntactically valid.
4. Abstracts local functions while unpacking dependent proofs, then restores
   them by equality substitution.
"""

from __future__ import annotations

import re
from collections import defaultdict
from graphlib import CycleError, TopologicalSorter
from itertools import groupby
from typing import Any

from pl_adapter.ir import (
    ByteSpan,
    ExplicitDecl,
    ImplicitAppItem,
    InvariantViolationError,
    LeanToken,
    TacticStepItem,
    count_forbidden_constructs,
    tokenize_lean,
    validate_explicit_ir,
    verify_adaptation_invariants,
)

_SIMPLE_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_PARAM_RE = re.compile(r"[^\W\d_][\w']*")
_CONTAINER_TACTIC_KINDS = frozenset(
    {
        "null",
        "ident",
        "by",
        "«;»",
        "«]»",
        "Lean.cdotTk",
    }
)

_DELIMS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
_OPEN_DELIMS = frozenset(_DELIMS)
_CLOSE_DELIMS = frozenset(_DELIMS.values())

# The order applies to competing source spans only. Independent insertions at
# the same boundary must retain their checked argument / dependency order.
RULE_PRIORITY = {
    "RULE-LINT-001": 0,
    "RULE-DEFEQ-001": 1,
    "RULE-HB-001": 2,
    "RULE-TC-001": 3,
    "RULE-TC-002": 3,  # Shares the same hoist, never a standalone insertion.
    "RULE-ELAB-001": 4,
    "RULE-ELAB-002": 5,
}
_EXPLICIT_RULE = {
    "abstract_pattern_dependency": "RULE-LINT-001",
    "hoist_let_instance": "RULE-TC-001",
    "named_implicit_fn_arg": "RULE-ELAB-001",
    "materialize_hole": "RULE-ELAB-002",
}


def candidate_key(record: dict[str, Any]) -> tuple[int, int, int]:
    start, end = record["span"]
    return RULE_PRIORITY[record["rule_id"]], start, -end


def splice_conflict(item: dict[str, Any], other: dict[str, Any]) -> bool:
    """A projection encloses its receiver without taking ownership of its bytes."""
    a, b = item["span"]
    c, d = other["span"]
    a = item.get("wrap_start", a)
    c = other.get("wrap_start", c)
    if b <= c or d <= a:
        return False
    # A replacement may lie wholly within the receiver. A replacement
    # swallowing the field head or either delimiter conflicts with the pair.
    if "wrap_start" in item and a <= c and d < b:
        return False
    if "wrap_start" in other and c <= a and b < d:
        return False
    return True


def expand_splices(records: list[dict[str, Any]]) -> list[tuple[ByteSpan, bytes]]:
    """Expand each surviving logical edit exactly once, after conflict resolution."""
    splices = []
    for edit in records:
        if "wrap_start" in edit:
            pos = edit["wrap_start"]
            splices.append((ByteSpan(pos, pos), b"("))
        splices.append((ByteSpan(*edit["span"]), edit["replacement"].encode()))
    return sorted(splices, key=lambda s: s[0])


def resolve_overlaps(
    candidates: list[dict[str, Any]],
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Resolve competing splices, returning winners in application order.

    A point insertion at the beginning or end of another edit survives. This
    lets a checked local instance precede a replacement of the entire tactic.
    """
    selected: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []
    for item in sorted(candidates, key=candidate_key):
        winner = next((prev for prev in selected if splice_conflict(item, prev)), None)
        if winner is None:
            selected.append(item)
        else:
            item.update(status="rejected", reason="overlap")
            conflicts.append({
                **item, "winner_span": winner["span"], "winner_rule_id": winner["rule_id"]
            })
    selected.sort(key=lambda item: item["span"])
    return selected, conflicts


def _is_container_tactic_kind(head_kind: str) -> bool:
    return (
        head_kind in _CONTAINER_TACTIC_KINDS
        or "tacticSeq" in head_kind
        or "byTactic" in head_kind
        or "cdot" in head_kind
        or "allGoals" in head_kind
        or "anyGoals" in head_kind
    )


def _is_clean_snippet(text: str, *, max_len: int = 320) -> bool:
    # The original check was made on the PP text verbatim.
    if not text or len(text) > max_len or text != text.strip():
        return False
    if not text.isprintable():
        return False
    markers = ("✝", "⋯", "?m.", "?u.", "?_", "_fvar.", "_private.", "-/")
    if any(marker in text for marker in markers):
        return False
    toks = tokenize_lean(text)
    if any(count_forbidden_constructs(toks).values()):
        return False
    stack: list[str] = []
    for tok in toks:
        if tok.kind in ("comment", "doc_comment") or tok.text in ("set_option", "?"):
            return False
        if tok.kind == "string":
            if len(tok.text) < 2 or tok.text[-1] != tok.text[0]:
                return False
        elif tok.kind == "ident":
            if tok.text.count("«") != tok.text.count("»"):
                return False
        elif tok.text in _OPEN_DELIMS:
            stack.append(_DELIMS[tok.text])
        elif tok.text in _CLOSE_DELIMS:
            if not stack or stack.pop() != tok.text:
                return False
    return not stack and text != "_"


def _is_binder_underscore(tokens: list[LeanToken], index: int) -> bool:
    """Guard against binder, pattern, projection and synthetic placeholder syntax."""
    following = [t.text for t in tokens[index + 1 : index + 3]]
    if (following and following[0] in {":=", "|"}) or following == ["=", ">"]:
        return True
    if index and tokens[index - 1].text in {"?", ".", "∀", "∃", "∑", "∏"}:
        return True
    for idx in range(index - 1, -1, -1):
        tok = tokens[idx]
        if tok.line != tokens[index].line or tok.text in {":=", ":", "=", ">", "↦", ","}:
            break
        if tok.text in {"fun", "λ", "obtain", "rintro", "intro", "let", "have", "|", "∀", "∃"}:
            return True
    return False


def _tactic_line_insert_offset(
    source_bytes: bytes,
    proof_span: ByteSpan,
    site_span: ByteSpan,
    tactic_steps: tuple[TacticStepItem, ...],
    checked_tactic: list[int] | None,
) -> tuple[int, str] | None:
    """Insert at the tactic in whose starting local context the instance was checked."""
    if tactic_steps or checked_tactic is not None:
        # Never fall back to an outer scope when the checked site is unsuitable.
        enclosing = (
            step.span for step in tactic_steps
            if not _is_container_tactic_kind(step.head_kind)
            and proof_span.contains(step.span) and step.span.contains(site_span)
            and (checked_tactic is None or step.span.to_list() == checked_tactic)
        )
        tactic = min(enclosing, key=lambda sp: (sp.length, -sp.start), default=None)
        if tactic is None:
            return None
        target = tactic.start
    else:
        # Legacy IR omitted tactic metadata. Accept only a plain, single-line
        # application on a line at the outer tactic block's indentation.
        start = source_bytes.rfind(b"\n", 0, site_span.start) + 1
        prefix = source_bytes[start:site_span.start]
        if b"\n" in site_span.slice_bytes(source_bytes) or not prefix.strip():
            return None
        indent = len(prefix) - len(prefix.lstrip(b" "))
        first_line = proof_span.slice_bytes(source_bytes).split(b"\n", 2)
        if len(first_line) < 2 or not first_line[1].strip():
            return None
        if indent != len(first_line[1]) - len(first_line[1].lstrip(b" ")):
            return None
        if not re.fullmatch(rb"[A-Za-z_][A-Za-z0-9_']* +[ (\[]*", prefix[indent:]):
            return None
        target = start + indent

    line_start = source_bytes.rfind(b"\n", 0, target) + 1
    if line_start <= proof_span.start:
        return None
    raw_prefix = source_bytes[line_start:target].decode("utf-8", errors="replace")
    if not re.fullmatch(r" *(?:· *)?", raw_prefix):
        return None
    stack: list[str] = []
    for tok in tokenize_lean(source_bytes[proof_span.start:target].decode("utf-8", errors="replace")):
        if tok.text in _OPEN_DELIMS:
            stack.append(_DELIMS[tok.text])
        elif tok.text in _CLOSE_DELIMS:
            if not stack or stack.pop() != tok.text:
                return None
    if stack:
        return None
    return target, " " * len(raw_prefix)


def _named_group(
    tokens: list[LeanToken],
    first: int,
    last: int,
    apps: list[ImplicitAppItem],
) -> tuple[tuple[str, str], ...]:
    """Use only a complete checked group from the widest application of this head."""
    head = tokens[first]
    if head.kind != "ident":
        return ()
    fn = apps[0].fn_name
    if all(app.head_end is not None for app in apps):
        # Only a parser-located field that was replayed in the original
        # application context can authorize insertion after a projection.
        if head.text.split(".")[-1] != fn.split(".")[-1]:
            return ()
    else:
        if first == last or tokens[first + 1].text == ".":
            return ()
        if first and tokens[first - 1].text in {"@", "."}:
            return ()
        if head.text != fn and head.text != "_root_." + fn and not fn.endswith("." + head.text):
            return ()
    widest = max(apps, key=lambda a: a.span.end)
    group = tuple((na["param"], na["val_pp"]) for na in widest.named_args)
    params = dict(group)
    if len(params) != len(group):
        return ()
    for app in apps:
        if not app.safe or app.fn_name != fn:
            return ()
        args = tuple((na["param"], na["val_pp"]) for na in app.named_args)
        if app.span == widest.span and args != group:
            return ()
        if any(params.get(p) != v for p, v in args):
            return ()
    for p, v in group:
        if not _PARAM_RE.fullmatch(p) or not _is_clean_snippet(v, max_len=200):
            return ()
    # Whitespace and comments may separate all three tokens.
    for idx in range(first + 1, last - 1):
        if (
            tokens[idx].text == "("
            and tokens[idx + 1].text in params
            and tokens[idx + 2].text == ":="
        ):
            return ()
    return group


def _abstract_pattern_dependencies(
    source: bytes, decl: ExplicitDecl
) -> list[tuple[ByteSpan, bytes, str]]:
    """Unpack a proof with a local function kept abstract in the pattern.

    Destructuring a dependent pair can force reduction of the entire body
    of a local function just to identify the constructors of a field's type.
    Generalize that dependency on the scrutinee and substitute it back
    immediately afterwards. The equality is proved by generalization.
    """
    edits = []
    proof = decl.proof_span
    if proof is None:
        return []
    steps = {t.span for t in decl.tactic_steps
             if t.head_kind.split(".")[-1] == "obtain" and proof.contains(t.span)}
    functions = {
        b.user_name: b.span for b in decl.non_whnf_fixed_binders
        if proof.contains(b.span) and b.type_head == "Forall" and _PARAM_RE.fullmatch(b.user_name)
        and b.span.slice_bytes(source) == b.user_name.encode()
    }
    for item in decl.raw.get("fixed_local_lets", []):
        if item.get("type_head") != "Forall":
            continue
        name = item["user_name"]
        site = ByteSpan(*item["span"])
        if proof.contains(site) and _PARAM_RE.fullmatch(name) and site.slice_bytes(source) == name.encode():
            functions[name] = site
    if not functions:
        return edits
    suffix = 0
    for step in sorted(steps):
        indent = source[source.rfind(b"\n", 0, step.start) + 1:step.start]
        if indent.strip():
            continue
        raw = step.slice_bytes(source)
        tokens = tokenize_lean(raw.decode())
        words = [tok.text for tok in tokens]
        if b"\n" in raw or words[:2] != ["obtain", "⟨"] or "⟩" not in words:
            continue
        close = words.index("⟩")
        if (len(words) <= close + 2 or words[close + 1] != ":="
                or any(t.kind != "ident" and t.text != "," for t in tokens[2:close])):
            continue
        pattern = raw[tokens[1].start_byte:tokens[close].end_byte].decode()
        value = raw[tokens[close + 2].start_byte:].decode()
        dependencies = sorted({
            dep for b in decl.non_whnf_fixed_binders
            if b.in_tactic_span == step and step.contains(b.span)
            for dep in b.local_let_deps if dep in functions and functions[dep].end < step.start
        }, key=lambda name: (functions[name], name))
        if not dependencies:
            continue
        while True:
            names = [f"_{prefix}{suffix}" for prefix in ("pack", "eq", "param")]
            suffix += 1
            if not any(name.encode() in source for name in names):
                break
        pack, eq, param = names
        replacement = ("\n" + indent.decode()).join([
            f"have {pack} := {value}",
            f"generalize {eq} : {dependencies[0]} = {param} at {pack}",
            f"obtain {pattern} := {pack}",
            f"subst {param}",
        ])
        edits.append((step, replacement.encode(), "abstract_pattern_dependency"))
    return edits


def _instance_dependencies(decl: ExplicitDecl) -> dict[tuple[int, str], set[str]]:
    """Read optional Expr-derived dependency edges from the IR extension.

    The v1 validator preserves extension fields in raw. Only string references
    to known types at the same scope will be used, never code from this field.
    """
    deps: dict[tuple[int, str], set[str]] = defaultdict(set)
    entries = [inst for app in decl.raw.get("implicit_apps") or ()
               for inst in app.get("synthesized_instances", ())]
    table = decl.raw.get("instance_dependencies")
    if isinstance(table, list):
        entries.extend(item for item in table if isinstance(item, dict))
    for inst in entries:
        tactic = inst.get("in_tactic_span")
        cls = inst.get("type_pp")
        types = inst.get("depends_on_types")
        if (isinstance(tactic, (list, tuple)) and len(tactic) == 2 and type(tactic[0]) is int
                and isinstance(cls, str) and isinstance(types, list)):
            deps[tactic[0], cls].update(ty for ty in types if isinstance(ty, str))
    return deps


def _preceding_instance_types(tokens: list[LeanToken], index: int) -> set[tuple[str, ...]]:
    """Recognize an adjacent generated letI block at this tactic's indentation."""
    indent = tokens[index].col
    found = set()
    while index:
        end = index
        while index and tokens[index - 1].line == tokens[end].line - 1:
            index -= 1
        if index == end:
            break
        first = index + int(tokens[index].text == "·")
        line = [tok.text for tok in tokens[first:end]]
        if tokens[first].col != indent or line[:3] != ["letI", ":", "("]:
            break
        depth = 1
        for i, text in enumerate(line[3:], start=3):
            depth += (text == "(") - (text == ")")
            if depth == 0:
                if line[i + 1:i + 3] == [":=", "("] and line[-1] == ")":
                    found.add(tuple(line[3:i]))
                break
    return found


def typed_reifications(tokens: list[LeanToken], base: int) -> tuple[list[ByteSpan], list[ByteSpan]]:
    """Locate complete typed constructor calls and live shared proof blocks.

    The emitter deliberately leaves constructor parameters to the expected
    type. Re-elaboration can expose those slots as new holes, or turn the
    whole shared proof into a nested term containing its previous bindings.
    Recognize the exact binding grammar, never a name or tactic in isolation.
    """
    stack: list[int] = []
    close: dict[int, int] = {}
    for i, token in enumerate(tokens):
        if token.text == "(":
            stack.append(i)
        elif token.text == ")" and stack:
            close[stack.pop()] = i
    words = [tok.text for tok in tokens]

    def value_span(colon: int) -> tuple[int, int] | None:
        ty_end = close.get(colon + 1)
        if (ty_end is None or words[colon] != ":" or words[ty_end + 1:ty_end + 3] != [":=", "("]
                or ty_end + 2 not in close):
            return None
        return ty_end + 2, close[ty_end + 2]

    def span(first: int, last: int) -> ByteSpan:
        return ByteSpan(base + tokens[first].start_byte, base + tokens[last].end_byte)

    instances: list[ByteSpan] = []
    blocks: list[ByteSpan] = []
    for i, token in enumerate(tokens):
        if token.text == "letI":
            value = value_span(i + 1)
            if value:
                start, end = value
                if (tokens[end].line == token.line and end > start + 2
                        and words[start + 1] == "@" and words[start + 2].startswith("_root_.")
                        and all(arg in {"_", "inferInstance"} for arg in words[start + 3:end])):
                    instances.append(span(i, end))
        if token.text != "by" or i + 1 == len(tokens):
            continue
        j = i + 1
        indent = tokens[j].col
        bindings: dict[str, tuple[int, int, int]] = {}
        while (j + 1 < len(tokens) and words[j] == "let" and tokens[j].col == indent
               and tokens[j].line == tokens[j - 1].line + 1 and re.fullmatch(r"_s\d+", words[j + 1])):
            name = words[j + 1]
            value = value_span(j + 2)
            if name in bindings or not value:
                break
            start, end = value
            minimum = 1 if words[start + 1:end] == ["by", "assumption"] else 2
            bindings[name] = (j + 1, end, minimum)
            j = end + 1
        if (not bindings or j + 1 not in close or words[j] != "exact" or tokens[j].col != indent
                or tokens[j].line != tokens[j - 1].line + 1):
            continue
        end = close[j + 1]
        if end + 1 < len(words) and words[end + 1] != ")":
            continue
        refs: dict[str, int] = defaultdict(int)
        for k in range(i + 1, end):
            head = words[k].partition(".")[0]
            if tokens[k].kind != "ident" or head not in bindings:
                continue
            binder, val_end, _ = bindings[head]
            if k == binder:
                continue
            if k <= val_end:  # Forward or self reference.
                break
            refs[head] += 1
        else:
            if all(refs[name] >= minimum for name, (_, _, minimum) in bindings.items()):
                blocks.append(span(i, end))
    return instances, blocks


def _plan_decl_edits(
    source_bytes: bytes,
    decl: ExplicitDecl,
) -> tuple[list[dict[str, Any]], list[dict[str, Any]], list[dict[str, Any]]]:
    """Record each attempted rule and resolve original-coordinate splices."""
    ps = decl.proof_span
    if ps is None or decl.kind not in {"theorem", "lemma"}:
        return [], [], []
    tokens = [
        tok for tok in tokenize_lean(ps.slice_bytes(source_bytes).decode("utf-8"))
        if tok.kind not in ("comment", "doc_comment")
    ]
    if not tokens:
        return [], [], []
    starts = {ps.start + tok.start_byte: i for i, tok in enumerate(tokens)}
    ends = {ps.start + tok.end_byte: i for i, tok in enumerate(tokens)}
    candidates: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []

    def record(kind: str, span: ByteSpan, sites: set[ByteSpan], **fields: Any) -> dict[str, Any]:
        rule = _EXPLICIT_RULE[kind]
        entry = {
            "decl": decl.name, "kind": kind, "span": span.to_list(),
            "rule_id": rule, "rule_ids": [rule],
            "site_spans": [site.to_list() for site in sorted(sites)],
            "status": "planned", **fields,
        }
        candidates.append(entry)
        return entry

    def reject(entry: dict[str, Any], reason: str, *, conflict: bool = False) -> None:
        entry.update(status="rejected", reason=reason)
        if conflict:
            conflicts.append(entry)

    # This extension is evidence for diagnostics only. A failed argument
    # replay cannot inherit the safe flag of a sibling at the same head.
    for raw in decl.raw.get("implicit_apps") or ():
        rejected = raw.get("rejected_named_args")
        if isinstance(rejected, list):
            site = ByteSpan(*raw["span"])
            for param in sorted(p for p in rejected if isinstance(p, str)):
                reject(record("named_implicit_fn_arg", site, {site}, param=param),
                       "argument_not_replay_verified")

    # Each hoist must already be checked at the insertion point. Multiple
    # applications can share a single dictionary in the same tactic context.
    hoists: dict[int, dict[str, dict[str, set[ByteSpan]]]] = defaultdict(
        lambda: defaultdict(lambda: defaultdict(set))
    )
    named: dict[int, list[ImplicitAppItem]] = defaultdict(list)
    for app in decl.implicit_apps:
        aligned = app.span.length > 0 and app.span.start in starts and app.span.end in ends
        if app.named_args:
            end = app.head_end or (ps.start + tokens[starts[app.span.start]].end_byte if aligned else None)
            if aligned and end is not None and end in ends:
                named[end].append(app)
            else:
                reject(record("named_implicit_fn_arg", app.span, {app.span}), "invalid_head")
        for inst in app.synthesized_instances:
            if not inst["mentions_local_let"]:
                continue
            ty_pp, val_pp = inst["type_pp"], inst["val_pp"]
            ins = None
            if (aligned and decl.is_by_tactic and tokens[0].text == "by" and app.safe
                    and _is_clean_snippet(ty_pp, max_len=240)
                    and _is_clean_snippet(val_pp, max_len=360)):
                ins = _tactic_line_insert_offset(
                    source_bytes, ps, app.span, decl.tactic_steps, inst.get("in_tactic_span")
                )
            if ins is None or ins[0] not in starts:
                reject(record("hoist_let_instance", app.span, {app.span}, type_pp=ty_pp),
                       "unsafe_instance_or_scope")
                continue
            pos, indent = ins
            statement = f"letI : ({ty_pp}) := ({val_pp})\n{indent}"
            hoists[pos][ty_pp][statement].add(app.span)

    dependencies = _instance_dependencies(decl)
    for pos, group in sorted(hoists.items()):
        existing = _preceding_instance_types(tokens, starts[pos])
        pending = {}

        def present(ty: str) -> bool:
            return bool(existing) and tuple(tok.text for tok in tokenize_lean(ty)) in existing

        for ty, alternatives in sorted(group.items()):
            sites = set().union(*alternatives.values())
            entry = record("hoist_let_instance", ByteSpan(pos, pos), sites, type_pp=ty)
            if len(alternatives) != 1:
                reject(entry, "ambiguous_instance", conflict=True)
                continue
            if len(sites) > 1:
                entry["rule_ids"].append("RULE-TC-002")
            if present(ty):
                entry["status"] = "already_explicit"
            else:
                entry["replacement"] = next(iter(alternatives))
                entry["depends_on_types"] = sorted(dependencies.get((pos, ty), ()))
                pending[ty] = entry

        # Do not authorize an insert via a dictionary which was itself
        # discarded, even when its dependency is several edges upstream.
        required = {
            ty: [dep for dep in entry["depends_on_types"] if not present(dep)]
            for ty, entry in pending.items()
        }
        while missing := [ty for ty, deps in required.items() if any(d not in required for d in deps)]:
            for ty in missing:
                del required[ty]
                reject(pending.pop(ty), "missing_instance_dependency", conflict=True)

        graph = TopologicalSorter(required)
        try:
            graph.prepare()
        except CycleError:
            # get_ready still gives the independently orderable component.
            pass
        rank = 0
        while graph.is_active():
            ready = sorted(graph.get_ready())
            for ty in ready:
                pending.pop(ty)["dependency_order"] = rank
                rank += 1
            graph.done(*ready)
        for entry in pending.values():
            reject(entry, "cyclic_instance_dependencies", conflict=True)

    for head_end, apps in sorted(named.items()):
        first = ends[head_end]
        last = ends[max(a.span.end for a in apps)]
        args = _named_group(tokens, first, last, apps)
        sites = {app.span for app in apps}
        if not args:
            for p in sorted({arg["param"] for app in apps for arg in app.named_args}):
                reject(record("named_implicit_fn_arg", ByteSpan(head_end, head_end), sites, param=p),
                       "inconsistent_or_unsafe_group", conflict=len(apps) > 1)
        elif first == last:
            # A bare projection and its new named arguments must stay atomic,
            # including both delimiters when combining with a subproof splice.
            values = "".join(f" ({p} := ({v}))" for p, v in args)
            record("named_implicit_fn_arg", ByteSpan(head_end, head_end), sites,
                   wrap_start=min(a.span.start for a in apps), replacement=values + ")")
        else:
            for p, v in args:
                record("named_implicit_fn_arg", ByteSpan(head_end, head_end),
                       {app.span for app in apps if any(arg["param"] == p for arg in app.named_args)},
                       param=p, replacement=f" ({p} := ({v}))")

    # A byte equal to '_' inside a string, comment, or identifier is not a hole.
    for span, items in groupby(decl.holes, key=lambda h: h.span):
        idx = starts.get(span.start)
        if idx is None or span.length != 1 or tokens[idx].text != "_":
            continue
        if _is_binder_underscore(tokens, idx):
            continue
        entry = record("materialize_hole", span, {span})
        hole = next(items)
        if any(other != hole for other in items):
            reject(entry, "ambiguous_hole", conflict=True)
        elif not hole.safe or not _is_clean_snippet(hole.expr_pp, max_len=160):
            reject(entry, "unsafe_hole")
        else:
            # Match wrapTermForSplice exactly, including already parenthesized terms.
            expr = hole.expr_pp
            entry["replacement"] = expr if _SIMPLE_IDENT_RE.fullmatch(expr) else f"({expr})"

    for span, replacement, kind in _abstract_pattern_dependencies(source_bytes, decl):
        record(kind, span, {span}, replacement=replacement.decode())

    if candidates:
        instances, blocks = typed_reifications(tokens, ps.start)
        for item in candidates:
            if item["status"] != "planned":
                continue
            sites = [ByteSpan(*site) for site in item["site_spans"]]
            if any(all(block.contains(site) for site in sites) for block in blocks):
                reject(item, "preserve_typed_dag")
            elif any(all(inst.contains(site) for site in sites) for inst in instances):
                reject(item, "typed_instance_constructor")

    # A stable sort preserves the argument order of a jointly replayed application.
    candidates.sort(key=lambda item: (
        *candidate_key(item), item.get("dependency_order", -1), item.get("type_pp", ""),
        item.get("param", "") if item["status"] == "rejected" else "",
    ))
    selected, discarded = resolve_overlaps([c for c in candidates if c["status"] == "planned"])
    return selected, candidates, conflicts + discarded


def apply_explicitizer(
    source: str,
    explicit_ir: dict[str, Any],
) -> tuple[str, dict[str, Any]]:
    """Deterministically apply InfoTree explicitization edits inside proof spans."""
    source_bytes = source.encode("utf-8")
    exp = validate_explicit_ir(explicit_ir, source_bytes=source_bytes)

    candidates: list[dict[str, Any]] = []
    conflicts: list[dict[str, Any]] = []
    accepted_records: list[dict[str, Any]] = []
    cur_bytes = source_bytes
    offset_shift = 0
    prev_end = 0
    for decl in exp.declarations:
        ps = decl.proof_span
        if ps is None:
            continue
        edits, attempted, discarded = _plan_decl_edits(source_bytes, decl)
        candidates.extend(attempted)
        conflicts.extend(discarded)
        if not edits:
            continue
        if ps.start < prev_end:
            for edit in edits:
                edit.update(status="rejected", reason="overlapping_declarations")
            conflicts.extend(edits)
            continue

        # Keep jointly verified arguments atomic. All coordinates refer to
        # the original file so the proof-DAG pass can compose the edits.
        replacement = bytearray()
        cursor = ps.start
        for splice, text in expand_splices(edits):
            replacement.extend(source_bytes[cursor:splice.start])
            replacement.extend(text)
            cursor = splice.end
        replacement.extend(source_bytes[cursor:ps.end])
        trial = cur_bytes[:ps.start + offset_shift] + replacement + cur_bytes[ps.end + offset_shift:]
        try:
            verify_adaptation_invariants(source_bytes, trial, explicit_ir=exp)
        except InvariantViolationError:
            for edit in edits:
                edit.update(status="rejected", reason="invariant_violation")
            conflicts.extend(edits)
            continue
        prev_end = ps.end
        cur_bytes = trial
        offset_shift += len(replacement) - ps.length
        accepted_records.extend({**edit, "status": "applied"} for edit in edits)

    return cur_bytes.decode("utf-8"), {
        "candidate_sites": len(candidates),
        "transformed_sites": len(accepted_records),
        "candidates": candidates,
        "conflicts": conflicts,
        "edits": accepted_records,
    }
