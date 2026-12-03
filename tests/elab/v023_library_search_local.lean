import Lean
import Lean.Elab.Parallel

/-!
`exact?`'s star lemmas (`Lean.Meta.LibrarySearch.getStarLemmas`) as official Lean v4.36.0 collects them.
PaperLean 0.2.3 had changed how they are collected (each local star lemma once, the same order on every query, a
backtracked local theorem dropped), which changed the messages of `exact? +all` (its suggestions and their order,
`library_search_all.lean`); messages must be official's, so `LibrarySearch.lean` is upstream's again (2026-12-01)
and this test records, as `.out.expected`, what official v4.36.0 prints for these observations: upstream appends
the current module's star lemmas to its process-wide list on every query (query `i` sees `i + 1` copies), keeps
the order of that list, and keeps a local theorem that was backtracked. Concurrent first queries race in
upstream's code (what the list holds depends on their order), so of them, last, only that they finish is checked.
-/

open Lean Meta

theorem v023LocalStar (P : Prop) (h : P) : P := h

run_meta do
  let mut previous : Option (Array Name) := none
  for i in [:4] do
    let _ ← LibrarySearch.libSearchFindDecls (mkConst ``True)
    let xs := (← LibrarySearch.getStarLemmas).map (·.1)
    logInfo m!"query {i}: v023LocalStar {(xs.filter (· == ``v023LocalStar)).size} times; \
      the earlier entries in the same order: {previous.map (fun p => xs.extract 0 p.size == p)}"
    previous := some xs
  let env ← getEnv
  let n := `v023TransientStar
  let type := mkForall `P .default (mkSort .zero)
    (mkForall `h .default (.bvar 0) (.bvar 1))
  let value := mkLambda `P .default (mkSort .zero)
    (mkLambda `h .default (.bvar 0) (.bvar 0))
  try
    addDecl (.thmDecl { name := n, levelParams := [], type, value })
    let _ ← LibrarySearch.libSearchFindDecls (mkConst ``True)
    logInfo m!"new local theorem present: {(← LibrarySearch.getStarLemmas).any (·.1 == n)}"
  finally
    setEnv env
  let _ ← LibrarySearch.libSearchFindDecls (mkConst ``True)
  logInfo m!"after backtracking, the theorem is listed: {(← LibrarySearch.getStarLemmas).any (·.1 == n)}"

run_meta do
  let tasks ← (List.range 4).mapM fun _ => MetaM.asTask' do
    let _ ← LibrarySearch.libSearchFindDecls (mkConst ``True)
    LibrarySearch.getStarLemmas
  for task in tasks do
    let _ ← task.get
  logInfo "concurrent queries finished"
