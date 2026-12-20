"""Schema validation, canonical serialization, and Lean source invariants for pl-adapter-ir/1."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import math
from typing import Any

EXPLICIT_IR_FORMAT = "pl-explicit-ir/1"
DAG_IR_FORMAT = "pl-dag-ir/1"

_HEX_CHARS = frozenset("0123456789abcdefABCDEF")

_PROOF_DECL_KINDS = frozenset({"theorem", "lemma"})

_DECL_MODIFIERS = frozenset(
    {
        "private",
        "protected",
        "noncomputable",
        "partial",
        "unsafe",
        "scoped",
        "local",
    }
)

_STRICT_TOP_COMMAND_KEYWORDS = frozenset(
    {
        "import",
        "export",
        "universe",
        "universes",
        "variable",
        "variables",
        "namespace",
        "section",
        "end",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "axiom",
        "constant",
        "structure",
        "class",
        "inductive",
        "coinductive",
        "example",
        "#check",
        "#eval",
        "#print",
        "#synth",
        "#reduce",
    }
)

_COL0_COMMAND_KEYWORDS = frozenset(
    {
        "open",
        "set_option",
        "omit",
        "include",
        "attribute",
        "instance",
        "notation",
        "prefix",
        "infix",
        "infixl",
        "infixr",
        "postfix",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
        "elab_rules",
        "initialize",
        "builtin_initialize",
        "deriving",
    }
)

_SCOPED_PREFIX_KEYWORDS = frozenset({"set_option", "omit", "include", "open"})

_FORBIDDEN_PROOF_SOLO_TOKENS = frozenset(
    {
        "sorry",
        "sorryAx",
        "ofReduceBool",
        "trustCompiler",
        "admit",
        "axiom",
        "native_decide",
        "maxHeartbeats",
        "unsafe",
        "implemented_by",
        "extern",
    }
)


class IRValidationError(ValueError):
    """Raised when an input IR payload violates pl-explicit-ir/1 or pl-dag-ir/1."""


class InvariantViolationError(ValueError):
    """Raised when an adapted Lean file violates structural or safety invariants."""


def _is_exact_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_nonneg_number(val: Any) -> bool:
    if not isinstance(val, (int, float)) or isinstance(val, bool):
        return False
    try:
        return val >= 0 and math.isfinite(val)
    except OverflowError:
        return False


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_dumps(obj: Any) -> str:
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def validate_sha256_hex(val: Any, *, field_name: str) -> str:
    if not isinstance(val, str) or len(val) != 64 or not all(ch in _HEX_CHARS for ch in val):
        raise IRValidationError(f"{field_name} must be a 64-character hex sha256 string")
    return val.lower()


@dataclass(frozen=True, order=True)
class ByteSpan:
    start: int
    end: int

    @property
    def length(self) -> int:
        return self.end - self.start

    def contains(self, other: ByteSpan) -> bool:
        return self.start <= other.start and other.end <= self.end

    def overlaps(self, other: ByteSpan) -> bool:
        return max(self.start, other.start) < min(self.end, other.end)

    def slice_bytes(self, data: bytes) -> bytes:
        return data[self.start : self.end]

    def to_list(self) -> list[int]:
        return [self.start, self.end]


def validate_byte_span(
    raw: Any,
    *,
    field_name: str,
    max_byte: int | None = None,
) -> ByteSpan:
    if not isinstance(raw, (list, tuple)) or len(raw) != 2:
        raise IRValidationError(f"{field_name} must be a 2-element [start_byte, end_byte] list")
    start, end = raw[0], raw[1]
    if not _is_exact_int(start) or not _is_exact_int(end):
        raise IRValidationError(f"{field_name} bounds must be exact integers")
    if start < 0 or end < start:
        raise IRValidationError(f"{field_name} must satisfy 0 <= start <= end (got {raw!r})")
    if max_byte is not None and end > max_byte:
        raise IRValidationError(
            f"{field_name} end byte {end} exceeds source length {max_byte}"
        )
    return ByteSpan(start=start, end=end)


@dataclass(frozen=True)
class HoleItem:
    span: ByteSpan
    expr_pp: str
    type_pp: str
    safe: bool


@dataclass(frozen=True)
class ImplicitAppItem:
    span: ByteSpan
    fn_name: str
    explicit_app_pp: str
    named_args: tuple[dict[str, str], ...]
    synthesized_instances: tuple[dict[str, Any], ...]
    safe: bool
    head_end: int | None = None


@dataclass(frozen=True)
class NonWhnfBinderItem:
    span: ByteSpan
    user_name: str
    type_head: str
    type_pp: str
    in_tactic_span: ByteSpan | None
    local_let_deps: tuple[str, ...] = ()


@dataclass(frozen=True)
class TacticStepItem:
    span: ByteSpan
    head_kind: str
    hb_delta: float
    goal_mvar_expr_pp: str
    safe: bool


@dataclass(frozen=True)
class ExplicitDecl:
    name: str
    kind: str
    decl_span: ByteSpan
    proof_span: ByteSpan | None
    is_by_tactic: bool
    hb_used: float
    hb_max: float
    holes: tuple[HoleItem, ...] = ()
    implicit_apps: tuple[ImplicitAppItem, ...] = ()
    non_whnf_fixed_binders: tuple[NonWhnfBinderItem, ...] = ()
    tactic_steps: tuple[TacticStepItem, ...] = ()
    raw: dict[str, Any] = field(default_factory=dict, repr=False, compare=False)

    @property
    def hb_ratio(self) -> float:
        if self.hb_max <= 0:
            return 0.0
        return float(self.hb_used) / float(self.hb_max)

    @property
    def candidate_site_count(self) -> int:
        safe_tactics = sum(1 for t in self.tactic_steps if t.safe)
        return (
            len(self.holes)
            + len(self.implicit_apps)
            + len(self.non_whnf_fixed_binders)
            + safe_tactics
        )


@dataclass(frozen=True)
class ValidatedExplicitIR:
    format: str
    source_sha256: str
    declarations: tuple[ExplicitDecl, ...]
    by_name: dict[str, ExplicitDecl]


@dataclass(frozen=True)
class DAGNode:
    node_id: int | str
    refcount: int
    expr_size: int
    is_prop: bool
    type_head: str
    pp_explicit: str
    deps: tuple[int | str, ...]


@dataclass(frozen=True)
class DAGDecl:
    name: str
    proof_span: ByteSpan | None
    nodes: tuple[DAGNode, ...]
    has_proof: bool
    total_expr_size: int
    shared_node_count: int
    decl_span: ByteSpan | None = None
    raw: dict[str, Any] = field(default_factory=dict, repr=False, compare=False)


@dataclass(frozen=True)
class ValidatedDAGIR:
    format: str
    source_sha256: str
    declarations: tuple[DAGDecl, ...]
    by_name: dict[str, DAGDecl]


def _validate_holes(raw_list: Any, *, max_byte: int | None, ctx: str) -> tuple[HoleItem, ...]:
    if raw_list is None:
        return ()
    if not isinstance(raw_list, list):
        raise IRValidationError(f"{ctx}.holes must be a list")
    items: list[HoleItem] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, dict):
            raise IRValidationError(f"{ctx}.holes[{idx}] must be an object")
        span = validate_byte_span(
            item.get("span"), field_name=f"{ctx}.holes[{idx}].span", max_byte=max_byte
        )
        expr_pp = item.get("expr_pp", "")
        type_pp = item.get("type_pp", "")
        safe = item.get("safe", False)
        if not isinstance(expr_pp, str) or not isinstance(type_pp, str):
            raise IRValidationError(f"{ctx}.holes[{idx}] expr_pp/type_pp must be strings")
        if not isinstance(safe, bool):
            raise IRValidationError(f"{ctx}.holes[{idx}].safe must be a boolean")
        items.append(HoleItem(span=span, expr_pp=expr_pp, type_pp=type_pp, safe=safe))
    items.sort(key=lambda x: (x.span.start, x.span.end, x.expr_pp))
    return tuple(items)


def _validate_implicit_apps(
    raw_list: Any, *, max_byte: int | None, ctx: str
) -> tuple[ImplicitAppItem, ...]:
    if raw_list is None:
        return ()
    if not isinstance(raw_list, list):
        raise IRValidationError(f"{ctx}.implicit_apps must be a list")
    items: list[ImplicitAppItem] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, dict):
            raise IRValidationError(f"{ctx}.implicit_apps[{idx}] must be an object")
        span = validate_byte_span(
            item.get("span"),
            field_name=f"{ctx}.implicit_apps[{idx}].span",
            max_byte=max_byte,
        )
        fn_name = item.get("fn_name", "")
        head_end = item.get("head_end")
        if head_end is not None and (type(head_end) is not int or not span.start < head_end <= span.end):
            raise IRValidationError(f"{ctx}.implicit_apps[{idx}].head_end outside application")
        explicit_app_pp = item.get("explicit_app_pp", "")
        safe = item.get("safe", False)
        if not isinstance(fn_name, str) or not isinstance(explicit_app_pp, str):
            raise IRValidationError(f"{ctx}.implicit_apps[{idx}] fn_name/explicit_app_pp must be str")
        if not isinstance(safe, bool):
            raise IRValidationError(f"{ctx}.implicit_apps[{idx}].safe must be bool")

        raw_named = item.get("named_args", [])
        if not isinstance(raw_named, list):
            raise IRValidationError(f"{ctx}.implicit_apps[{idx}].named_args must be a list")
        named_args: list[dict[str, str]] = []
        for n_idx, na in enumerate(raw_named):
            if not isinstance(na, dict):
                raise IRValidationError(f"{ctx}.implicit_apps[{idx}].named_args[{n_idx}] must be dict")
            param = na.get("param", "")
            val_pp = na.get("val_pp", "")
            if not isinstance(param, str) or not isinstance(val_pp, str):
                raise IRValidationError(
                    f"{ctx}.implicit_apps[{idx}].named_args[{n_idx}] param/val_pp must be str"
                )
            named_args.append({"param": param, "val_pp": val_pp})

        raw_insts = item.get("synthesized_instances", [])
        if not isinstance(raw_insts, list):
            raise IRValidationError(
                f"{ctx}.implicit_apps[{idx}].synthesized_instances must be a list"
            )
        insts: list[dict[str, Any]] = []
        for s_idx, si in enumerate(raw_insts):
            if not isinstance(si, dict):
                raise IRValidationError(
                    f"{ctx}.implicit_apps[{idx}].synthesized_instances[{s_idx}] must be dict"
                )
            mentions_let = si.get("mentions_local_let", False)
            if not isinstance(mentions_let, bool):
                raise IRValidationError(
                    f"{ctx}.implicit_apps[{idx}].synthesized_instances[{s_idx}].mentions_local_let must be bool"
                )
            site = f"{ctx}.implicit_apps[{idx}].synthesized_instances[{s_idx}]"
            inst = {key: si.get(key, "") for key in ("type_pp", "val_pp")}
            if not all(isinstance(v, str) for v in inst.values()):
                raise IRValidationError(f"{site} type_pp/val_pp must be strings")
            inst["mentions_local_let"] = mentions_let
            if "in_tactic_span" in si:
                enclosing = validate_byte_span(
                    si["in_tactic_span"], field_name=f"{site}.in_tactic_span", max_byte=max_byte
                )
                if not enclosing.contains(span):
                    raise IRValidationError(f"{site}.in_tactic_span must contain application")
                inst["in_tactic_span"] = enclosing.to_list()
            insts.append(inst)
        items.append(
            ImplicitAppItem(
                span=span,
                fn_name=fn_name,
                explicit_app_pp=explicit_app_pp,
                named_args=tuple(named_args),
                synthesized_instances=tuple(insts),
                safe=safe,
                head_end=head_end,
            )
        )
    items.sort(key=lambda x: (x.span.start, x.span.end, x.fn_name))
    return tuple(items)


def _validate_binders(
    raw_list: Any, *, max_byte: int | None, ctx: str
) -> tuple[NonWhnfBinderItem, ...]:
    if raw_list is None:
        return ()
    if not isinstance(raw_list, list):
        raise IRValidationError(f"{ctx}.non_whnf_fixed_binders must be a list")
    items: list[NonWhnfBinderItem] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, dict):
            raise IRValidationError(f"{ctx}.non_whnf_fixed_binders[{idx}] must be an object")
        span = validate_byte_span(
            item.get("span"),
            field_name=f"{ctx}.non_whnf_fixed_binders[{idx}].span",
            max_byte=max_byte,
        )
        t_raw = item.get("in_tactic_span")
        in_tactic = (
            validate_byte_span(
                t_raw,
                field_name=f"{ctx}.non_whnf_fixed_binders[{idx}].in_tactic_span",
                max_byte=max_byte,
            )
            if t_raw is not None
            else None
        )
        user_name = item.get("user_name", "")
        deps = item.get("local_let_deps", [])
        if not isinstance(deps, list) or not all(isinstance(name, str) and name for name in deps):
            raise IRValidationError(f"{ctx}.non_whnf_fixed_binders[{idx}].local_let_deps must be names")
        type_head = item.get("type_head", "")
        type_pp = item.get("type_pp", "")
        if (
            not isinstance(user_name, str)
            or not isinstance(type_head, str)
            or not isinstance(type_pp, str)
        ):
            raise IRValidationError(
                f"{ctx}.non_whnf_fixed_binders[{idx}] string fields must be str"
            )
        items.append(
            NonWhnfBinderItem(
                span=span,
                user_name=user_name,
                type_head=type_head,
                type_pp=type_pp,
                in_tactic_span=in_tactic,
                local_let_deps=tuple(deps),
            )
        )
    items.sort(key=lambda x: (x.span.start, x.span.end, x.user_name))
    return tuple(items)


def _validate_tactic_steps(
    raw_list: Any, *, max_byte: int | None, ctx: str
) -> tuple[TacticStepItem, ...]:
    if raw_list is None:
        return ()
    if not isinstance(raw_list, list):
        raise IRValidationError(f"{ctx}.tactic_steps must be a list")
    items: list[TacticStepItem] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, dict):
            raise IRValidationError(f"{ctx}.tactic_steps[{idx}] must be an object")
        span = validate_byte_span(
            item.get("span"),
            field_name=f"{ctx}.tactic_steps[{idx}].span",
            max_byte=max_byte,
        )
        head_kind = item.get("head_kind", "")
        hb_delta = item.get("hb_delta", 0)
        goal_pp = item.get("goal_mvar_expr_pp", "")
        safe = item.get("safe", False)
        if not isinstance(head_kind, str) or not isinstance(goal_pp, str):
            raise IRValidationError(f"{ctx}.tactic_steps[{idx}] head_kind/goal_mvar_expr_pp must be str")
        if not _is_nonneg_number(hb_delta):
            raise IRValidationError(f"{ctx}.tactic_steps[{idx}].hb_delta must be finite and nonnegative")
        if not isinstance(safe, bool):
            raise IRValidationError(f"{ctx}.tactic_steps[{idx}].safe must be bool")
        items.append(
            TacticStepItem(
                span=span,
                head_kind=head_kind,
                hb_delta=float(hb_delta),
                goal_mvar_expr_pp=goal_pp,
                safe=safe,
            )
        )
    items.sort(key=lambda x: (x.span.start, x.span.end, x.head_kind))
    return tuple(items)


def validate_explicit_ir(
    payload: Any,
    *,
    source_bytes: bytes | None = None,
    verify_source_hash: bool = True,
) -> ValidatedExplicitIR:
    """Validate a pl-explicit-ir/1 dictionary and return canonical typed records."""
    if not isinstance(payload, dict):
        raise IRValidationError("Explicit IR root must be a JSON object")
    fmt = payload.get("format")
    if fmt != EXPLICIT_IR_FORMAT:
        raise IRValidationError(
            f"Expected Explicit IR format {EXPLICIT_IR_FORMAT!r}, got {fmt!r}"
        )

    raw_sha = payload.get("source_sha256")
    source_sha = validate_sha256_hex(raw_sha, field_name="source_sha256")
    max_byte = len(source_bytes) if source_bytes is not None else None
    if source_bytes is not None and verify_source_hash:
        actual_sha = sha256_bytes(source_bytes)
        if actual_sha != source_sha:
            raise IRValidationError(
                f"Explicit IR source_sha256 {source_sha} does not match source {actual_sha}"
            )

    raw_decls = payload.get("declarations")
    if not isinstance(raw_decls, list):
        raise IRValidationError("Explicit IR 'declarations' must be a list")

    decls: list[ExplicitDecl] = []
    by_name: dict[str, ExplicitDecl] = {}
    for idx, d in enumerate(raw_decls):
        ctx = f"declarations[{idx}]"
        if not isinstance(d, dict):
            raise IRValidationError(f"{ctx} must be an object")
        name = d.get("name")
        if not isinstance(name, str) or not name.strip():
            raise IRValidationError(f"{ctx}.name must be a non-empty string")
        if name in by_name:
            raise IRValidationError(f"{ctx} duplicate declaration name {name!r}")
        kind = d.get("kind")
        if not isinstance(kind, str) or not kind.strip():
            raise IRValidationError(f"{ctx}.kind must be a non-empty string")

        raw_proof_span = d.get("proof_span")
        proof_span = (
            validate_byte_span(
                raw_proof_span, field_name=f"{ctx}.proof_span", max_byte=max_byte
            )
            if raw_proof_span is not None
            else None
        )
        raw_decl_span = d.get("decl_span")
        if raw_decl_span is not None:
            decl_span = validate_byte_span(
                raw_decl_span, field_name=f"{ctx}.decl_span", max_byte=max_byte
            )
        elif proof_span is not None:
            decl_span = proof_span
        else:
            raise IRValidationError(f"{ctx} must provide decl_span")

        if proof_span is not None and not decl_span.contains(proof_span):
            raise IRValidationError(
                f"{ctx}.proof_span {proof_span.to_list()} lies outside decl_span {decl_span.to_list()}"
            )

        is_by_tactic = d.get("is_by_tactic", False)
        if not isinstance(is_by_tactic, bool):
            raise IRValidationError(f"{ctx}.is_by_tactic must be a boolean")

        hb_used = d.get("hb_used", 0)
        hb_max = d.get("hb_max", 200000)
        if not _is_nonneg_number(hb_used):
            raise IRValidationError(f"{ctx}.hb_used must be a non-negative number")
        if not _is_nonneg_number(hb_max):
            raise IRValidationError(f"{ctx}.hb_max must be a non-negative number")

        rec = ExplicitDecl(
            name=name,
            kind=kind,
            decl_span=decl_span,
            proof_span=proof_span,
            is_by_tactic=is_by_tactic,
            hb_used=float(hb_used),
            hb_max=float(hb_max),
            holes=_validate_holes(d.get("holes"), max_byte=max_byte, ctx=ctx),
            implicit_apps=_validate_implicit_apps(
                d.get("implicit_apps"), max_byte=max_byte, ctx=ctx
            ),
            non_whnf_fixed_binders=_validate_binders(
                d.get("non_whnf_fixed_binders"), max_byte=max_byte, ctx=ctx
            ),
            tactic_steps=_validate_tactic_steps(
                d.get("tactic_steps"), max_byte=max_byte, ctx=ctx
            ),
            raw=d,
        )
        decls.append(rec)
        by_name[name] = rec

    decls.sort(
        key=lambda x: (
            x.proof_span.start if x.proof_span is not None else x.decl_span.start,
            x.proof_span.end if x.proof_span is not None else x.decl_span.end,
            x.name,
        )
    )
    return ValidatedExplicitIR(
        format=EXPLICIT_IR_FORMAT,
        source_sha256=source_sha,
        declarations=tuple(decls),
        by_name=by_name,
    )


def _validate_dag_nodes(raw_nodes: Any, *, ctx: str) -> tuple[DAGNode, ...]:
    if raw_nodes is None:
        return ()
    node_entries: list[dict[str, Any]] = []
    if isinstance(raw_nodes, list):
        for idx, entry in enumerate(raw_nodes):
            if not isinstance(entry, dict):
                raise IRValidationError(f"{ctx}.nodes[{idx}] must be an object")
            node_entries.append(entry)
    elif isinstance(raw_nodes, dict):
        for k in sorted(raw_nodes.keys(), key=str):
            entry = raw_nodes[k]
            if not isinstance(entry, dict):
                raise IRValidationError(f"{ctx}.nodes[{k!r}] must be an object")
            merged = dict(entry)
            merged.setdefault("id", k)
            node_entries.append(merged)
    else:
        raise IRValidationError(f"{ctx}.nodes must be a list or object")

    nodes: list[DAGNode] = []
    seen_ids: set[int | str] = set()
    deps_map: dict[int | str, tuple[int | str, ...]] = {}

    for idx, n in enumerate(node_entries):
        nid = n.get("id")
        if isinstance(nid, bool) or not isinstance(nid, (int, str)):
            raise IRValidationError(f"{ctx}.nodes[{idx}].id must be an int or string")
        if isinstance(nid, str) and not nid:
            raise IRValidationError(f"{ctx}.nodes[{idx}].id cannot be empty")
        if nid in seen_ids:
            raise IRValidationError(f"{ctx}.nodes has duplicate node id {nid!r}")
        seen_ids.add(nid)

        refcount = n.get("refcount", 1)
        expr_size = n.get("expr_size", 1)
        if not _is_exact_int(refcount) or refcount < 0:
            raise IRValidationError(f"{ctx}.nodes[{idx}].refcount must be a non-negative int")
        if not _is_exact_int(expr_size) or expr_size < 0:
            raise IRValidationError(f"{ctx}.nodes[{idx}].expr_size must be a non-negative int")

        is_prop = n.get("is_prop", False)
        if not isinstance(is_prop, bool):
            raise IRValidationError(f"{ctx}.nodes[{idx}].is_prop must be a boolean")

        type_head = n.get("type_head", "")
        if not isinstance(type_head, str):
            raise IRValidationError(f"{ctx}.nodes[{idx}].type_head must be a string")

        pp_explicit = n.get("pp_explicit", n.get("expr_pp", n.get("pp", "")))
        if not isinstance(pp_explicit, str):
            raise IRValidationError(f"{ctx}.nodes[{idx}].pp_explicit must be a string")

        raw_deps = n.get("deps", [])
        if not isinstance(raw_deps, list):
            raise IRValidationError(f"{ctx}.nodes[{idx}].deps must be a list")
        deps: list[int | str] = []
        for d_idx, dep in enumerate(raw_deps):
            if isinstance(dep, bool) or not isinstance(dep, (int, str)):
                raise IRValidationError(
                    f"{ctx}.nodes[{idx}].deps[{d_idx}] must be an int or string"
                )
            if dep == nid:
                raise IRValidationError(f"{ctx}.nodes[{idx}] ({nid!r}) has a self-dependency")
            deps.append(dep)

        deps_tuple = tuple(deps)
        deps_map[nid] = deps_tuple
        nodes.append(
            DAGNode(
                node_id=nid,
                refcount=refcount,
                expr_size=expr_size,
                is_prop=is_prop,
                type_head=type_head,
                pp_explicit=pp_explicit,
                deps=deps_tuple,
            )
        )

    # Verify DAG acyclicity across declared node IDs.
    state: dict[int | str, int] = {}
    for nid in deps_map:
        if state.get(nid, 0) == 2:
            continue
        stack: list[tuple[int | str, int]] = [(nid, 0)]
        state[nid] = 1
        while stack:
            cur, pos = stack[-1]
            cur_deps = deps_map.get(cur, ())
            if pos < len(cur_deps):
                stack[-1] = (cur, pos + 1)
                nxt = cur_deps[pos]
                if nxt not in deps_map:
                    continue
                nxt_state = state.get(nxt, 0)
                if nxt_state == 1:
                    raise IRValidationError(f"{ctx}.nodes contains a dependency cycle at {nxt!r}")
                if nxt_state == 0:
                    state[nxt] = 1
                    stack.append((nxt, 0))
            else:
                state[cur] = 2
                stack.pop()

    return tuple(nodes)


def validate_dag_ir(
    payload: Any,
    *,
    source_bytes: bytes | None = None,
    verify_source_hash: bool = True,
) -> ValidatedDAGIR:
    """Validate a pl-dag-ir/1 dictionary and return canonical typed records."""
    if not isinstance(payload, dict):
        raise IRValidationError("DAG IR root must be a JSON object")
    fmt = payload.get("format")
    if fmt != DAG_IR_FORMAT:
        raise IRValidationError(f"Expected DAG IR format {DAG_IR_FORMAT!r}, got {fmt!r}")

    raw_sha = payload.get("source_sha256", "")
    if raw_sha != "" or (source_bytes is not None and verify_source_hash):
        source_sha = validate_sha256_hex(raw_sha, field_name="source_sha256")
        if source_bytes is not None and verify_source_hash:
            actual_sha = sha256_bytes(source_bytes)
            if actual_sha != source_sha:
                raise IRValidationError(
                    f"DAG IR source_sha256 {source_sha} does not match source {actual_sha}"
                )
    else:
        source_sha = sha256_bytes(source_bytes) if source_bytes is not None else ""

    max_byte = len(source_bytes) if source_bytes is not None else None
    raw_container = (
        payload.get("declarations")
        if "declarations" in payload
        else payload.get("theorems")
    )
    if raw_container is None:
        raise IRValidationError("DAG IR must contain 'declarations' (list or object)")

    raw_entries: list[dict[str, Any]] = []
    if isinstance(raw_container, list):
        for idx, item in enumerate(raw_container):
            if not isinstance(item, dict):
                raise IRValidationError(f"DAG declarations[{idx}] must be an object")
            raw_entries.append(item)
    elif isinstance(raw_container, dict):
        for name_key in sorted(raw_container.keys(), key=str):
            item = raw_container[name_key]
            if not isinstance(item, dict):
                raise IRValidationError(f"DAG declarations[{name_key!r}] must be an object")
            merged = dict(item)
            merged.setdefault("name", name_key)
            raw_entries.append(merged)
    else:
        raise IRValidationError("DAG IR 'declarations' must be a list or object")

    decls: list[DAGDecl] = []
    by_name: dict[str, DAGDecl] = {}
    for idx, d in enumerate(raw_entries):
        ctx = f"dag.declarations[{idx}]"
        name = d.get("name")
        if not isinstance(name, str) or not name.strip():
            raise IRValidationError(f"{ctx}.name must be a non-empty string")
        if name in by_name:
            raise IRValidationError(f"{ctx} duplicate declaration name {name!r}")
        raw_ps = d.get("proof_span")
        proof_span = (
            validate_byte_span(raw_ps, field_name=f"{ctx}.proof_span", max_byte=max_byte)
            if raw_ps is not None
            else None
        )
        decl_span = (
            validate_byte_span(
                d.get("decl_span"), field_name=f"{ctx}.decl_span", max_byte=max_byte
            )
            if d.get("decl_span") is not None
            else None
        )

        nodes = _validate_dag_nodes(d.get("nodes"), ctx=ctx)
        explicit_ok = d.get("available", d.get("ok", True))
        if not isinstance(explicit_ok, bool):
            raise IRValidationError(f"{ctx}.available/ok must be boolean")
        for key in ("replay_verified", "whole_proof_available"):
            if key in d and not isinstance(d[key], bool):
                raise IRValidationError(f"{ctx}.{key} must be boolean")
        has_err = bool(d.get("error"))
        has_term_text = any(
            isinstance(d.get(k), str) and bool(d.get(k, "").strip())
            for k in (
                "root_pp",
                "root_explicit_pp",
                "root_expr_pp",
                "proof_term_pp",
                "body_pp",
                "term_pp",
            )
        )
        raw_subs = d.get("subproofs", [])
        if not isinstance(raw_subs, list):
            raise IRValidationError(f"{ctx}.subproofs must be a list")
        has_subproofs = False
        for sub_idx, item in enumerate(raw_subs):
            site = f"{ctx}.subproofs[{sub_idx}]"
            if not isinstance(item, dict):
                raise IRValidationError(f"{site} must be an object")
            for key in ("safe", "replay_verified"):
                if key in item and not isinstance(item[key], bool):
                    raise IRValidationError(f"{site}.{key} must be boolean")
            if item.get("safe"):
                _validate_dag_nodes(item.get("nodes"), ctx=site)
                has_subproofs = True
        has_root_id = d.get("root") is not None or d.get("root_id") is not None
        has_proof = bool(
            explicit_ok
            and not has_err
            and (len(nodes) > 0 or has_term_text or has_root_id or has_subproofs)
        )

        total_size = sum(n.expr_size for n in nodes)
        shared_cnt = sum(1 for n in nodes if n.refcount > 1 and not n.is_prop)
        rec = DAGDecl(
            name=name,
            proof_span=proof_span,
            nodes=nodes,
            has_proof=has_proof,
            total_expr_size=total_size,
            shared_node_count=shared_cnt,
            decl_span=decl_span,
            raw=d,
        )
        decls.append(rec)
        by_name[name] = rec

    decls.sort(
        key=lambda x: (
            x.proof_span.start if x.proof_span is not None else -1,
            x.name,
        )
    )
    return ValidatedDAGIR(
        format=DAG_IR_FORMAT,
        source_sha256=source_sha,
        declarations=tuple(decls),
        by_name=by_name,
    )


# ---------------------------------------------------------------------------
# Lean 4 lexical & top-level command parser for strict invariant checks
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LeanToken:
    kind: str  # "ident" | "punct" | "string" | "comment" | "doc_comment"
    text: str
    start_byte: int
    end_byte: int
    line: int
    col: int


@dataclass(frozen=True)
class LeanCommand:
    keyword: str
    start_byte: int
    end_byte: int
    header_end_byte: int | None  # Byte right after top-level ':=' for theorem/lemma


def _is_ident_start(ch: str) -> bool:
    if not ch:
        return False
    if ch.isalpha() or ch == "_":
        return True
    # Common Lean Unicode identifier starters (Greek/math letters), excluding brackets/operators.
    code = ord(ch)
    if code > 127 and ch not in "«»⟨⟩⦃⦄‹›⟪⟫→←↔↦∀∃λ∑∏∫≤≥≠≈≡∧∨¬×÷±·∘⊗⊕⊖⊘⊙⊢⊨⊤⊥∈∉⊆⊇⊂⊃∪∩":
        return ch.isalnum()
    return False


def _is_ident_continue(ch: str) -> bool:
    if not ch:
        return False
    if _is_ident_start(ch) or ch.isdigit() or ch in "'!?":
        return True
    if ch in "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ":
        return True
    return False


def tokenize_lean(source: str) -> list[LeanToken]:
    """Tokenize Lean 4 source into exact byte-indexed tokens, handling nested comments & strings."""
    tokens: list[LeanToken] = []
    n = len(source)
    # Precompute char index -> UTF-8 byte offset deterministically in O(n).
    byte_offsets = [0] * (n + 1)
    acc = 0
    for idx, ch in enumerate(source):
        byte_offsets[idx] = acc
        acc += len(ch.encode("utf-8"))
    byte_offsets[n] = acc

    i = 0
    line = 1
    col = 0

    def advance(step: int = 1) -> None:
        nonlocal i, line, col
        for _ in range(step):
            if source[i] == "\n":
                line += 1
                col = 0
            else:
                col += 1
            i += 1

    while i < n:
        ch = source[i]
        if ch in " \t\r\n":
            advance(1)
            continue

        start_i = i
        start_line = line
        start_col = col

        # Line comment: -- ...
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                advance(1)
            tokens.append(
                LeanToken(
                    kind="comment",
                    text=source[start_i:i],
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        # Nested block / doc comment: /- ... -/
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            is_doc = i + 2 < n and source[i + 2] in "-!" and (i + 3 >= n or source[i + 3] != "/")
            depth = 1
            advance(2)
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    advance(2)
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    advance(2)
                else:
                    advance(1)
            tokens.append(
                LeanToken(
                    kind="doc_comment" if is_doc else "comment",
                    text=source[start_i:i],
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        # String literal: "..."
        if ch == '"':
            advance(1)
            while i < n:
                if source[i] == "\\":
                    advance(min(2, n - i))
                elif source[i] == '"':
                    advance(1)
                    break
                else:
                    advance(1)
            tokens.append(
                LeanToken(
                    kind="string",
                    text=source[start_i:i],
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        # Char literal: 'a' or '\n' (avoid confusing prime identifier suffix, handled in ident)
        if ch == "'" and i + 2 < n:
            if source[i + 1] != "\\" and source[i + 2] == "'":
                advance(3)
                tokens.append(
                    LeanToken(
                        kind="string",
                        text=source[start_i:i],
                        start_byte=byte_offsets[start_i],
                        end_byte=byte_offsets[i],
                        line=start_line,
                        col=start_col,
                    )
                )
                continue
            if source[i + 1] == "\\" and i + 3 < n and source[i + 3] == "'":
                advance(4)
                tokens.append(
                    LeanToken(
                        kind="string",
                        text=source[start_i:i],
                        start_byte=byte_offsets[start_i],
                        end_byte=byte_offsets[i],
                        line=start_line,
                        col=start_col,
                    )
                )
                continue

        # Hash command keyword (#check, #print, #eval, #synth, #reduce)
        if ch == "#" and i + 1 < n and _is_ident_start(source[i + 1]):
            advance(1)
            while i < n and _is_ident_continue(source[i]):
                advance(1)
            tokens.append(
                LeanToken(
                    kind="ident",
                    text=source[start_i:i],
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        # Identifier (with optional guillemet segments «...» and hierarchical dots Foo.bar)
        if _is_ident_start(ch) or ch == "«":
            while i < n:
                if source[i] == "«":
                    advance(1)
                    while i < n and source[i] != "»":
                        advance(1)
                    if i < n and source[i] == "»":
                        advance(1)
                elif _is_ident_continue(source[i]):
                    advance(1)
                elif (
                    source[i] == "."
                    and i + 1 < n
                    and (_is_ident_start(source[i + 1]) or source[i + 1] == "«")
                ):
                    advance(1)
                else:
                    break
            tokens.append(
                LeanToken(
                    kind="ident",
                    text=source[start_i:i],
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        # Multi-character punctuation
        two = source[i : i + 2] if i + 1 < n else ""
        if two in (":=", "@[", "->", "<-", "<=", ">=", "==", "!=", "&&", "||", ":>"):
            advance(2)
            tokens.append(
                LeanToken(
                    kind="punct",
                    text=two,
                    start_byte=byte_offsets[start_i],
                    end_byte=byte_offsets[i],
                    line=start_line,
                    col=start_col,
                )
            )
            continue

        advance(1)
        tokens.append(
            LeanToken(
                kind="punct",
                text=ch,
                start_byte=byte_offsets[start_i],
                end_byte=byte_offsets[i],
                line=start_line,
                col=start_col,
            )
        )

    return tokens


_OPEN_BRACKETS = frozenset({"(", "[", "{", "@[", "⦃", "⟨"})
_CLOSE_BRACKETS = frozenset({")", "]", "}", "⦄", "⟩"})


def _find_proof_header_end(code_tokens: list[LeanToken], cmd_start_idx: int, cmd_end_idx: int) -> int | None:
    """Return end_byte of the top-level ':=' that introduces a theorem/lemma proof body."""
    depth = 0
    seen_kw = False
    seen_name = False
    seen_type_colon = False
    pending_let_assigns = 0

    for idx in range(cmd_start_idx, cmd_end_idx):
        tok = code_tokens[idx]
        txt = tok.text

        if tok.kind == "punct" and txt in _OPEN_BRACKETS:
            depth += 1
            continue
        if tok.kind == "punct" and txt in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            continue

        if depth != 0:
            continue

        if not seen_kw:
            if tok.kind == "ident" and txt in _PROOF_DECL_KINDS:
                seen_kw = True
            continue

        if not seen_name:
            if tok.kind == "ident":
                seen_name = True
            continue

        if tok.kind == "punct" and txt == ":" and not seen_type_colon:
            seen_type_colon = True
            continue

        if seen_type_colon and tok.kind == "ident" and txt in ("let", "have"):
            pending_let_assigns += 1
            continue

        if tok.kind == "punct" and txt == ":=":
            if pending_let_assigns > 0:
                pending_let_assigns -= 1
                continue
            return tok.end_byte

    return None


def _next_starts_command(code_tokens: list[LeanToken], start_idx: int) -> bool:
    """Return True if the tokens beginning at start_idx start a Lean top-level command."""
    n = len(code_tokens)
    idx = start_idx
    while idx < n:
        tok = code_tokens[idx]
        if tok.kind == "doc_comment":
            idx += 1
            continue
        if tok.kind == "punct" and tok.text == "@[":
            depth = 1
            idx += 1
            while idx < n and depth > 0:
                t2 = code_tokens[idx]
                if t2.kind == "punct" and t2.text in _OPEN_BRACKETS:
                    depth += 1
                elif t2.kind == "punct" and t2.text in _CLOSE_BRACKETS:
                    depth -= 1
                idx += 1
            continue
        if tok.kind == "ident" and tok.text in _DECL_MODIFIERS:
            idx += 1
            continue
        return tok.kind == "ident" and (
            tok.text in _STRICT_TOP_COMMAND_KEYWORDS
            or tok.text in _COL0_COMMAND_KEYWORDS
        )
    return False


def _find_scoped_prefix_in_idx(code_tokens: list[LeanToken], start_idx: int) -> int | None:
    """Return the token index of `in` for a scoped command prefix (`set_option ... in`,
    `omit ... in`, `include ... in`, `open ... in`), or None if standalone."""
    start_tok = code_tokens[start_idx]
    start_kw = start_tok.text
    start_line = start_tok.line
    depth = 0
    limit = min(len(code_tokens), start_idx + 256)
    for idx in range(start_idx + 1, limit):
        tok = code_tokens[idx]
        if tok.kind == "punct" and tok.text in _OPEN_BRACKETS:
            if depth == 0 and tok.text == "@[":
                return None
            depth += 1
            continue
        if tok.kind == "punct" and tok.text in _CLOSE_BRACKETS:
            if depth == 0:
                return None
            depth -= 1
            continue
        if depth != 0:
            continue
        if tok.kind == "doc_comment":
            return None
        if tok.kind == "ident":
            if tok.text == "in":
                if _next_starts_command(code_tokens, idx + 1):
                    return idx
                return None
            if idx == start_idx + 1 and start_kw == "open" and tok.text == "scoped":
                continue
            if (
                tok.text in _STRICT_TOP_COMMAND_KEYWORDS
                or tok.text in _COL0_COMMAND_KEYWORDS
                or (tok.text in _DECL_MODIFIERS and tok.line > start_line)
            ):
                return None
    return None


def _has_open_in_clause(code_tokens: list[LeanToken], open_idx: int) -> bool:
    """Return True if `open ... in` appears as an expression-scoped open rather than a command."""
    depth = 0
    limit = min(len(code_tokens), open_idx + 40)
    open_line = code_tokens[open_idx].line
    for idx in range(open_idx + 1, limit):
        tok = code_tokens[idx]
        if tok.kind == "punct" and tok.text in _OPEN_BRACKETS:
            depth += 1
            continue
        if tok.kind == "punct" and tok.text in _CLOSE_BRACKETS:
            if depth == 0:
                return False
            depth -= 1
            continue
        if depth == 0 and tok.kind == "ident":
            if tok.text == "in":
                return True
            if tok.text in _STRICT_TOP_COMMAND_KEYWORDS and tok.line > open_line:
                return False
    return False


def parse_lean_commands(source: str, *, tokens: list[LeanToken] | None = None) -> list[LeanCommand]:
    """Split a Lean 4 module into top-level commands with exact byte boundaries."""
    all_tokens = tokens if tokens is not None else tokenize_lean(source)
    code_tokens = [t for t in all_tokens if t.kind != "comment"]
    total_bytes = len(source.encode("utf-8"))
    if not code_tokens:
        return []

    cmd_starts: list[tuple[int, str]] = []  # (index in code_tokens, keyword)
    depth = 0
    prefix_start_idx: int | None = None
    current_cmd_col = 0
    in_proof_cmd = False

    i = 0
    m = len(code_tokens)
    while i < m:
        tok = code_tokens[i]
        txt = tok.text

        if tok.kind == "punct" and txt in _OPEN_BRACKETS:
            if depth == 0 and txt == "@[" and prefix_start_idx is None:
                prefix_start_idx = i
            depth += 1
            i += 1
            continue

        if tok.kind == "punct" and txt in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue

        if depth != 0:
            i += 1
            continue

        if tok.kind == "doc_comment":
            if prefix_start_idx is None:
                prefix_start_idx = i
            i += 1
            continue

        if tok.kind == "ident" and txt in _SCOPED_PREFIX_KEYWORDS:
            p_col = code_tokens[prefix_start_idx].col if prefix_start_idx is not None else tok.col
            if not in_proof_cmd or p_col <= current_cmd_col:
                in_idx = _find_scoped_prefix_in_idx(code_tokens, i)
                if in_idx is not None:
                    if prefix_start_idx is None:
                        prefix_start_idx = i
                    current_cmd_col = code_tokens[prefix_start_idx].col
                    in_proof_cmd = False
                    i = in_idx + 1
                    continue

        if tok.kind == "ident" and txt in _DECL_MODIFIERS:
            # Treat modifier as starting a command prefix if at column 0 or not deep inside a proof.
            if not in_proof_cmd or tok.col <= current_cmd_col:
                if prefix_start_idx is None:
                    prefix_start_idx = i
                i += 1
                continue

        is_new_cmd = False
        if tok.kind == "ident":
            if txt in _STRICT_TOP_COMMAND_KEYWORDS:
                is_new_cmd = True
            elif txt in _COL0_COMMAND_KEYWORDS:
                p_col = code_tokens[prefix_start_idx].col if prefix_start_idx is not None else tok.col
                if not in_proof_cmd or p_col <= current_cmd_col:
                    if txt == "open" and in_proof_cmd and _has_open_in_clause(code_tokens, i):
                        is_new_cmd = False
                    else:
                        is_new_cmd = True

        if is_new_cmd:
            start_idx = prefix_start_idx if prefix_start_idx is not None else i
            cmd_starts.append((start_idx, txt))
            current_cmd_col = code_tokens[start_idx].col
            in_proof_cmd = txt in _PROOF_DECL_KINDS or txt in ("def", "abbrev", "instance", "example")
            prefix_start_idx = None
        else:
            prefix_start_idx = None

        i += 1

    if not cmd_starts:
        return [
            LeanCommand(
                keyword="<module>",
                start_byte=0,
                end_byte=total_bytes,
                header_end_byte=None,
            )
        ]

    commands: list[LeanCommand] = []
    for c_idx, (tok_idx, kw) in enumerate(cmd_starts):
        start_b = 0 if c_idx == 0 else code_tokens[tok_idx].start_byte
        end_tok_idx = cmd_starts[c_idx + 1][0] if c_idx + 1 < len(cmd_starts) else m
        end_b = code_tokens[end_tok_idx].start_byte if c_idx + 1 < len(cmd_starts) else total_bytes
        hdr_end = (
            _find_proof_header_end(code_tokens, tok_idx, end_tok_idx)
            if kw in _PROOF_DECL_KINDS
            else None
        )
        commands.append(
            LeanCommand(
                keyword=kw,
                start_byte=start_b,
                end_byte=end_b,
                header_end_byte=hdr_end,
            )
        )
    return commands


def count_forbidden_constructs(tokens: list[LeanToken]) -> dict[str, int]:
    """Count forbidden proof/option tokens outside comments and string literals."""
    counts: dict[str, int] = {
        **dict.fromkeys(sorted(_FORBIDDEN_PROOF_SOLO_TOKENS), 0),
        "synthInstance_maxHeartbeats": 0,
        "linter_option": 0,
    }
    for tok in tokens:
        if tok.kind != "ident":
            continue
        # Lean accepts qualified and escaped names, including _root_.Lean.«name».
        parts = [s.removeprefix("«").removesuffix("»") for s in tok.text.split(".")]
        for part in parts:
            if part in _FORBIDDEN_PROOF_SOLO_TOKENS:
                counts[part] += 1
        if len(parts) >= 2 and parts[0] == "synthInstance" and parts[1] == "maxHeartbeats":
            counts["synthInstance_maxHeartbeats"] += 1
        if len(parts) >= 2 and parts[0] == "linter":
            counts["linter_option"] += 1
    return counts


def extract_import_header_bytes(source_bytes: bytes, commands: list[LeanCommand]) -> bytes:
    """Return the exact leading header + import commands slice of a Lean module."""
    last_import_end = 0
    for cmd in commands:
        if cmd.keyword == "import":
            last_import_end = cmd.end_byte
        else:
            break
    return source_bytes[:last_import_end]


def verify_adaptation_invariants(
    orig_bytes: bytes,
    adapted_bytes: bytes,
    *,
    explicit_ir: ValidatedExplicitIR | None = None,
) -> dict[str, Any]:
    """Verify all structural, header, signature, proof_span, and anti-cheat token invariants.

    Raises InvariantViolationError on any violation.
    """
    if explicit_ir is not None and explicit_ir.source_sha256 != sha256_bytes(orig_bytes):
        raise InvariantViolationError("Proof spans belong to a different original source")
    if b"\r" in adapted_bytes and b"\r" not in orig_bytes:
        raise InvariantViolationError("Adapted output introduced non-canonical CR (\\r) bytes")

    try:
        orig_text = orig_bytes.decode("utf-8")
        adapted_text = adapted_bytes.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise InvariantViolationError(f"UTF-8 decode failure: {exc}") from exc

    orig_tokens = tokenize_lean(orig_text)
    adapted_tokens = tokenize_lean(adapted_text)
    orig_cmds = parse_lean_commands(orig_text, tokens=orig_tokens)
    adapted_cmds = parse_lean_commands(adapted_text, tokens=adapted_tokens)

    if not orig_cmds and orig_bytes != adapted_bytes:
        raise InvariantViolationError("No proof commands available for edits")

    # 1. Header import lines 100% byte-for-byte unchanged.
    orig_hdr = extract_import_header_bytes(orig_bytes, orig_cmds)
    adapted_hdr = extract_import_header_bytes(adapted_bytes, adapted_cmds)
    if orig_hdr != adapted_hdr:
        raise InvariantViolationError("Module header / import section was modified")

    orig_imports = [
        orig_bytes[c.start_byte : c.end_byte] for c in orig_cmds if c.keyword == "import"
    ]
    adapted_imports = [
        adapted_bytes[c.start_byte : c.end_byte] for c in adapted_cmds if c.keyword == "import"
    ]
    if orig_imports != adapted_imports:
        raise InvariantViolationError("Import command sequence changed")

    # 2. Command-by-command signature & non-proof byte identity check.
    if len(orig_cmds) != len(adapted_cmds):
        raise InvariantViolationError(
            f"Top-level command count changed: {len(orig_cmds)} -> {len(adapted_cmds)}"
        )

    changed_command_indices: list[int] = []
    for idx, (oc, ac) in enumerate(zip(orig_cmds, adapted_cmds)):
        if oc.keyword != ac.keyword:
            raise InvariantViolationError(
                f"Top-level command #{idx} keyword changed: {oc.keyword!r} -> {ac.keyword!r}"
            )
        orig_slice = orig_bytes[oc.start_byte : oc.end_byte]
        adapted_slice = adapted_bytes[ac.start_byte : ac.end_byte]
        if orig_slice == adapted_slice:
            continue

        changed_command_indices.append(idx)
        if oc.keyword not in _PROOF_DECL_KINDS:
            raise InvariantViolationError(
                f"Non-proof command #{idx} ({oc.keyword!r}) was modified"
            )
        if oc.header_end_byte is None or ac.header_end_byte is None:
            raise InvariantViolationError(
                f"{oc.keyword} command #{idx} modified without a verifiable ':=' header boundary"
            )

        orig_sig = orig_bytes[oc.start_byte : oc.header_end_byte]
        adapted_sig = adapted_bytes[ac.start_byte : ac.header_end_byte]
        if orig_sig != adapted_sig:
            raise InvariantViolationError(
                f"{oc.keyword} command #{idx} signature header before ':=' was modified"
            )

        # Check modified proof body tokens for any forbidden constructs or set_option.
        proof_start = ac.header_end_byte
        proof_end = ac.end_byte
        body_tokens = [
            t
            for t in adapted_tokens
            if t.start_byte >= proof_start and t.end_byte <= proof_end
        ]
        body_forbidden = count_forbidden_constructs(body_tokens)
        for key, cnt in body_forbidden.items():
            if cnt > 0:
                raise InvariantViolationError(
                    f"Modified proof in command #{idx} contains forbidden construct {key!r} ({cnt})"
                )
        for t in body_tokens:
            if t.kind == "ident" and t.text == "set_option":
                raise InvariantViolationError(
                    f"Modified proof in command #{idx} injects 'set_option'"
                )

    # 3. Whole-file non-increase check on forbidden tokens.
    orig_counts = count_forbidden_constructs(orig_tokens)
    adapted_counts = count_forbidden_constructs(adapted_tokens)
    for key, new_cnt in adapted_counts.items():
        old_cnt = orig_counts.get(key, 0)
        if new_cnt > old_cnt:
            raise InvariantViolationError(
                f"Forbidden construct {key!r} count increased ({old_cnt} -> {new_cnt})"
            )

    # 4. If explicit_ir is available, verify that EVERY byte outside declared theorem/lemma
    #    proof_spans is 100% byte-for-byte identical.
    if explicit_ir is not None:
        allowed_spans: list[ByteSpan] = []
        for decl in explicit_ir.declarations:
            if decl.proof_span is None:
                continue
            if decl.kind not in _PROOF_DECL_KINDS:
                continue
            allowed_spans.append(decl.proof_span)
        allowed_spans.sort()

        for idx in changed_command_indices:
            oc = orig_cmds[idx]
            ac = adapted_cmds[idx]
            cmd_spans = [
                sp
                for sp in allowed_spans
                if oc.start_byte <= sp.start and sp.end <= oc.end_byte
            ]
            if not cmd_spans:
                raise InvariantViolationError(
                    f"Modified command #{idx} at bytes [{oc.start_byte}, {oc.end_byte}] "
                    f"has no enclosed theorem/lemma proof_span in explicit_ir"
                )
            # Only an enclosing proof may authorize edits. Taking the convex hull
            # of disjoint spans would also authorize tampering in the gap.
            outer = max(cmd_spans, key=lambda sp: sp.length)
            if not all(outer.contains(sp) for sp in cmd_spans):
                raise InvariantViolationError(f"Ambiguous proof_spans for command #{idx}")
            env_start, env_end = outer.start, outer.end
            if oc.header_end_byte is not None and env_start < oc.header_end_byte:
                raise InvariantViolationError(
                    f"explicit_ir proof_span [{env_start}, {env_end}] intrudes into "
                    f"signature header before ':=' (header_end={oc.header_end_byte})"
                )
            prefix_len = env_start - oc.start_byte
            suffix_len = oc.end_byte - env_end
            ac_len = ac.end_byte - ac.start_byte
            if ac_len < prefix_len + suffix_len:
                raise InvariantViolationError(
                    f"Modified command #{idx} shrank below outside-proof_span envelope"
                )
            if orig_bytes[oc.start_byte : env_start] != adapted_bytes[ac.start_byte : ac.start_byte + prefix_len]:
                raise InvariantViolationError(
                    f"Bytes before proof_span in command #{idx} were modified"
                )
            if suffix_len > 0 and (
                orig_bytes[env_end : oc.end_byte] != adapted_bytes[ac.end_byte - suffix_len : ac.end_byte]
            ):
                raise InvariantViolationError(
                    f"Bytes after proof_span in command #{idx} were modified"
                )

    return {
        "commands_total": len(orig_cmds),
        "commands_modified": len(changed_command_indices),
        "imports_count": len(orig_imports),
        "forbidden_counts": adapted_counts,
    }
