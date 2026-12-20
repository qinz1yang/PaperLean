import ExportProofDAG

-- Accept flags before or after the three legacy positional arguments.
-- Select by the exact name used in the IR, including any namespace.
private def parseArgs (args : List String) :
    Option (String × String × String × Option (Std.HashSet String) × Bool) := do
  let trace := args.contains "--profile"
  let args := args.filter (· != "--profile")
  let (setup, src, out, flags) ← match args with
    | a :: b :: c :: more =>
      if a.startsWith "--" then
        match args.reverse with
        | z :: y :: x :: opts => some (x, y, z, opts.reverse)
        | _ => none
      else some (a, b, c, more)
    | _ => none
  guard (![setup, src, out].any (·.startsWith "--"))
  match flags with
  | [] | ["--all-decls"] => return (setup, src, out, none, trace)
  | ["--only-decls", csv] | ["--decls", csv] =>
    let names := (csv.splitOn ",").map (·.trimAscii.toString)
    guard (names.all fun n => !n.isEmpty && !n.startsWith "--")
    return (setup, src, out, some (Std.HashSet.ofList names), trace)
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  let some (setupPath, srcPath, outJsonPath, onlyDecls, trace) := parseArgs args
    | IO.println "Usage: pl-export-proof-dag <setup.json> <source.lean> <out.json> [--all-decls | --only-decls <csv>] [--profile]"
      return if args == ["--help"] then 0 else 2
  let names := (onlyDecls.getD {}).toList.toArray
  let result ← PlBatch.runFile setupPath srcPath (PlExportDAG.visitFrame trace) names "pl-dag-ir/1" false
  IO.FS.writeFile ⟨outJsonPath⟩ (result.compress ++ "\n")
  return 0
