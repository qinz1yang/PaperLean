import BatchFrontendWorker

unsafe def main (args : List String) : IO UInt32 :=
  PlBatch.serve none none args
