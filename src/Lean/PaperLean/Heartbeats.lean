/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.System.IO

set_option genSizeOf false
set_option genInjectivity false

public section

/-!
Per-declaration heartbeat recording for `paperlean build --official-heartbeats`
(`src/paperlean/heartbeats.cpp`). Disabled unless `PAPERLEAN_HEARTBEATS_FILE` is set.
-/

namespace Lean.PaperLean

/-- Whether per-declaration heartbeat recording is active (`PAPERLEAN_HEARTBEATS_FILE` is set). -/
@[extern "lean_paperlean_heartbeats_enabled"]
opaque heartbeatsEnabled : BaseIO Bool

/-- Records one declaration/task heartbeat interval `(start, stop, maxHb)` and its source range
`(line, col)..(endLine, endCol)` in memory, restoring the thread's heartbeat counter to `stop`. -/
@[extern "lean_paperlean_heartbeats_record"]
opaque recordHeartbeat (name : @& String) (line col endLine endCol : UInt32)
    (start stop maxHb : UInt64) : BaseIO Unit

/-- Atomically writes all recorded declaration heartbeat intervals to `PAPERLEAN_HEARTBEATS_FILE`. -/
@[extern "lean_paperlean_heartbeats_write"]
opaque writeHeartbeats (modName version build githash : @& String) : IO Unit

end Lean.PaperLean
