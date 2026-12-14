/--
Check that public `IO.FS.realPath` preserves upstream Lean v4.36.0 POSIX exception compatibility
(reporting `noFileOrDirectory`, errno 2, when `realpath(3)` fails on ENOTDIR or EACCES).
-/
private def check (kind path : String) : IO Unit := do
  try
    let r ← IO.FS.realPath path
    throw <| IO.userError s!"{kind}: realPath unexpectedly succeeded with {r}"
  catch e =>
    match e with
    | .noFileOrDirectory _ 2 _ =>
        IO.println s!"{kind}: matched upstream noFileOrDirectory (2)"
    | _ =>
        throw <| IO.userError s!"{kind}: diverged from upstream realPath error: {e}"

def main (args : List String) : IO Unit := do
  match args with
  | [notDir, permission] =>
      check "notDir" notDir
      if permission.isEmpty then
        IO.println "permission: skipped (running as root)"
      else
        check "permission" permission
  | _ => throw <| IO.userError "expected <not-a-directory-child> <unreadable-child>"
