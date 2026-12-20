import ExtractInfo
import ExportProofDAG

unsafe def main (args : List String) : IO UInt32 :=
  PlBatch.serve (some PlExtractInfo.batchVisit) (some PlExportDAG.batchVisit) args
