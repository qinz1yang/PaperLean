# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests the names in the records of `paperlean prepare`'s analysis (`Lean.PaperLean.nameKey`): every name, also
# a quoted identifier's with tabs, newlines or dots, has a key without tabs or newlines that reads back as that
# name and no other, and only such keys are read; and that `EvalVerdicts` reads the records about
# interpret-only declarations strictly: a record that is not as the analysis writes it (a name that is not a
# key, another number of fields, a count of `interp` records that does not match, a process's `interp-error`)
# leaves them not done and is told, so that no module is certified (`evalImpurities`).
cat > "$TMP_DIR/keys.lean" <<'EOF'
import Lean.PaperLean.NativeLibs
open Lean Lean.PaperLean

def names : List Name :=
  [`a, `a.b.c, .str .anonymous "tab\there", .str .anonymous "new\nline", .str .anonymous "dot.ted",
   .str (.str .anonymous "dot") "ted", .num `x 0, .num (.num `x 10) 3, .str .anonymous "", .str `p "«»",
   .str .anonymous "ä→\u0000", `inFunction._closed_2, .num .anonymous 7]

def notKeys : List String :=
  ["x", "sA1", "s6", "s6g", "n01", "n", "n-1", "s61.", ".s61", "s61..n1", "s61\tn1", "S61", "n1_0", " s61"]

def check (ok : Bool) (what : String) : IO Unit := unless ok do throw (IO.userError what)

def main : IO Unit := do
  for n in names do
    let k := nameKey n
    check (nameOfKey? k == some n) s!"no round trip for {repr n}: {k}"
    check (!k.any (fun c => c == '\t' || c == '\n')) s!"a tab or newline in the key of {repr n}"
  -- (distinct names, distinct keys)
  let keys := names.map nameKey
  check (keys.eraseDups.length == keys.length) "two names with one key"
  for k in notKeys do check (nameOfKey? k).isNone s!"read as a key: {repr k}"
  let f := "/m/A.olean"
  let good := [s!"lazy-panic\t{f}\t{nameKey `a._closed_0}", "interp-begin", s!"interp\t{f}\t{nameKey `a}",
    s!"interp\t{f}\t{nameKey (.str .anonymous "tab\there")}", "interp-done\t2"]
  let v := good.foldl EvalVerdicts.add {}
  check (v.interpDone && v.malformed.isEmpty) "well-formed records not done"
  check ((v.interpretOnly.getD ⟨f⟩ #[]).size == 2) "the interpret-only declarations were not read"
  let body := good.take 4
  let bad : List (String × List String) := [
    ("an unkeyed name", body ++ [s!"interp\t{f}\ttab\there", "interp-done\t3"]),
    ("a name with a tab, unkeyed", body ++ [s!"interp\t{f}\ta\tb", "interp-done\t2"]),
    ("a missing field", body ++ [s!"interp\t{f}", "interp-done\t2"]),
    ("a count that does not match", body ++ ["interp-done\t3"]),
    ("a count that is not a number", body ++ ["interp-done\ttwo"]),
    ("an interp-error", body ++ ["interp-error\ta seed is not a name key", "interp-done\t2"]),
    ("a malformed lazy-panic", [s!"lazy-panic\t{f}\tnot a key"] ++ body.drop 1 ++ ["interp-done\t2"]),
    ("a malformed record in an earlier run", body ++ [s!"interp\t{f}\tx", "interp-begin", "interp-done\t0"])]
  for (what, lines) in bad do
    let v := lines.foldl EvalVerdicts.add {}
    check (!v.interpDone && !v.malformed.isEmpty) s!"accepted with {what}"
  IO.println "NAME-KEYS-OK"
EOF
capture lean --run "$TMP_DIR/keys.lean"
check_out_contains "NAME-KEYS-OK"
