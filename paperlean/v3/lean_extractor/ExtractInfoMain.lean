import ExtractInfo

unsafe def main (args : List String) : IO UInt32 := do
  let [setupPath, srcPath, outJsonPath] := args
    | IO.println "Usage: pl-extract-info <setup.json> <source.lean> <out.json>"
      return if args == ["--help"] then 0 else 2
  let result ← PlBatch.runFile setupPath srcPath PlExtractInfo.batchVisit #[] "pl-explicit-ir/1" true
  IO.FS.writeFile ⟨outJsonPath⟩ (result.pretty 2 ++ "\n")
  return 0
