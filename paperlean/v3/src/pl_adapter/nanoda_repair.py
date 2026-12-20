"""Guarded projection factoring for a Stock image rejected by nanoda.

Read only the verifier's staged object and export. A rewrite is a proposal.
The caller must recompile it, compare declarations and replay both kernels
before publishing anything.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess

from .ir import sha256_bytes
from .nanoda import replay_env
from .receipt_trust import StockVerifier


_RULES = {"direct": "KRULE-1", "delta": "KRULE-2", "transport": "KRULE-3", "field": "KRULE-4"}
_IDENT = re.compile(r"(?<![\w'.])(?:[\w']+\.)*[\w']+(?![\w'.])")


class KernelBoundary(ValueError):
    """The entire module stays unchanged if even one site cannot be repaired."""

    def __init__(self, entries: list[dict]):
        self.entries = entries
        super().__init__(", ".join(f"{e['code']}: {e['reason']}" for e in entries))


def _scan(paper: Path, stock: StockVerifier, module: str, obj: Path, export: Path) -> list[dict]:
    tool = paper / "bin/pl-analyze-nanoda"
    if tool.resolve(strict=True) != tool:
        raise ValueError("redirected nanoda analyzer")
    # Explicit import artifacts give the staged object its actual module name
    # without shadowing sibling modules on Stock's package search path.
    env = dict(replay_env(stock, obj.parent), LD_LIBRARY_PATH=str(paper / "lib/lean"))
    proc = subprocess.run([tool, "--object", obj, export, module], env=env, cwd=obj.parent,
                          stdin=subprocess.DEVNULL, capture_output=True, timeout=stock.timeout)
    if proc.returncode or b"PANIC" in proc.stderr:
        detail = proc.stderr.decode(errors="replace")[-1000:]
        raise RuntimeError(f"nanoda analysis failed ({proc.returncode}): {detail}")
    row = json.loads(proc.stdout)
    if (not isinstance(row, dict) or row.get("module") != module
            or not isinstance(row.get("hits"), list) or not isinstance(row.get("holes"), list)):
        raise ValueError("incomplete nanoda analysis")
    if row["holes"]:
        raise KernelBoundary([dict(module=module, decl=name, code="KBOUNDARY-3",
                             reason="admitted declaration in Stock object") for name in row["holes"]])
    return [dict(hit, module=module) for hit in row["hits"]]


def _proof_span(text: str, hit: dict) -> tuple[int, int]:
    """Convert Lean's one-based lines and zero-based Unicode columns to text offsets."""
    rows = text.split("\n")

    def offset(line: int, col: int) -> int:
        if not 1 <= line <= len(rows) or not 0 <= col <= len(rows[line - 1].rstrip("\r")):
            raise ValueError("invalid declaration range")
        return sum(len(row) + 1 for row in rows[:line - 1]) + col

    start = offset(hit["line"], hit["col"])
    end = offset(hit["endLine"], hit["endCol"])
    # Reject ambiguous syntax instead of editing a local assignment inside a binder.
    closing = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    stack = []
    for match in re.finditer(r'--|/-|"|[()\[\]{}⦃⦄]|:=|\b(?:let|have|portable\w*)\b', text[start:end]):
        token = match.group()
        if token == ":=":
            if not stack:
                return start + match.end(), end
        elif token in closing:
            stack.append(closing[token])
        elif not stack or stack.pop() != token:
            break
    raise ValueError("cannot locate an unambiguous top-level assignment")


def _transform(old: str, hit: dict) -> str:
    layout = re.fullmatch(r"(\s*by\s*?\n)( +)(\S.*)", old, re.S)
    if not layout or re.search(r'--|/-|"|\bportable\w*', old):
        raise ValueError("unsupported tactic layout or name capture")
    by, indent, first = layout.groups()
    body = indent + first
    head, kind = hit["op"], hit["kind"]
    if not _IDENT.fullmatch(head):
        raise ValueError("unsupported projection operand")
    if kind == "field":
        if body.strip() != "rfl":
            raise ValueError("cannot reify the common field")
        return by + indent + f"exact Eq.trans (b := {head}) rfl rfl"

    # Private theorem names in the object can carry a module prefix.
    # Recover each spelling actually used in the tactic proof.
    names = {name.rsplit(".", 1)[-1]: name for name in [head, *hit["facts"]]}
    if len(names) != len(hit["facts"]) + 1:
        raise ValueError("ambiguous reference")
    found = {}
    for token in _IDENT.findall(body):
        name = names.get(token.rsplit(".", 1)[-1])
        if name and ("." + name).endswith("." + token):
            found[token] = name
    facts = [fact for fact in hit["facts"] if fact in found.values()]
    lines, labels = [], []
    prefix = ""
    if kind == "delta":
        unfold = re.match(r" +unfold +([\w.']+) *\n", body)
        if not unfold:
            raise ValueError("no explicit definition to open propositionally")
        # Referencing .eq_def can emit a new named equation theorem.
        # Build the alias expansion locally, unfolding only its right side.
        lines.append(f"have portableLaw0 := Eq.refl (@{unfold[1]})")
        lines.append(f"conv at portableLaw0 => rhs; delta {unfold[1]}")
        labels.append("portableLaw0")
        prefix = indent + "rw [portableLaw0]\n"
        body = body[unfold.end():]
    elif kind == "transport" and len(facts) < 2:
        raise ValueError("missing named transport operands")
    substitutions = {head: "portableOp"}
    for fact in facts:
        label = f"portableLaw{len(labels)}"
        labels.append(label)
        spelling = next((k for k, v in found.items() if v == fact), fact)
        lines.append(f"have {label} := @{spelling}")
        substitutions[fact] = label
    location = " at " + " ".join(labels) + " ⊢" if labels else ""
    lines.append(f"generalize @{head} = portableOp{location}")
    lines.append("as_aux_lemma =>")
    new = _IDENT.sub(lambda m: substitutions.get(found.get(m.group()), m.group()), body)
    return by + "".join(indent + line + "\n" for line in lines) + re.sub(r"(?m)^", "  ", prefix + new)


def repair(paper: Path, stock: StockVerifier, module: str, data: bytes,
           obj: Path, export: Path) -> tuple[bytes, list[dict]]:
    """Return candidate bytes and a source-ordered record of the changed proof spans."""
    hits = _scan(paper, stock, module, obj, export)
    if not hits:
        raise KernelBoundary([dict(module=module, code="KBOUNDARY-2",
                             reason="no supported projection site for this divergence")])
    text = data.decode()
    edits, boundaries = [], []
    for hit in hits:
        kind = hit["kind"]
        if kind == "boundary":
            boundaries.append(dict(hit, code="KBOUNDARY-1"))
            continue
        if kind not in _RULES:
            raise ValueError("unknown projection kind")
        try:
            start, end = _proof_span(text, hit)
            old = text[start:end]
            new = _transform(old.replace("\r\n", "\n"), hit)
            if "\r\n" in old:
                new = new.replace("\n", "\r\n")
        except ValueError as error:
            boundaries.append(dict(hit, code="KBOUNDARY-2", reason=str(error)))
            continue
        lo, hi = (len(text[:i].encode()) for i in (start, end))
        replacement = new.encode()
        change = dict(hit, rule=_RULES[kind], proof_span_bytes=[lo, hi],
                      new_bytes=len(replacement), old_sha256=sha256_bytes(data[lo:hi]),
                      new_sha256=sha256_bytes(replacement))
        edits.append((lo, hi, replacement, change))
    if boundaries:
        raise KernelBoundary(boundaries)

    cursor, parts, changes = 0, [], []
    for lo, hi, replacement, change in sorted(edits, key=lambda edit: edit[0]):
        if lo < cursor:
            raise KernelBoundary([dict(change, code="KBOUNDARY-2", reason="overlapping proof spans")])
        parts.extend((data[cursor:lo], replacement))
        changes.append(change)
        cursor = hi
    return b"".join([*parts, data[cursor:]]), changes


def verify_repair(paper: Path, stock: StockVerifier, module: str, obj: Path, export: Path) -> None:
    """Reject surviving monitored risks in the freshly compiled candidate."""
    hits = _scan(paper, stock, module, obj, export)
    if hits:
        raise KernelBoundary([dict(hit, code="KBOUNDARY-3",
                             reason="a monitored risk survived command replay") for hit in hits])
