import Std.Internal.UV.Loop

def main : IO Unit := do
  Std.Internal.UV.Loop.configure {}
  Std.Internal.UV.Loop.configure { accumulateIdleTime := true }
  discard Std.Internal.UV.Loop.alive
