/-
Copyright (c) 2026 PaperLean contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

prelude
public import Init.System.IO

/-!
Hook called by `Lake.Build.Actions` to route opted-in `paperlean build` compiles to fork servers
(`Lake.PaperLean.Server`). Keeping the hook in a leaf module that imports only `Init.System.IO`
avoids adding synchronization or `Lake.PaperLean.*` imports to `Lake.Build.Actions`'s transitive
closure (`tests/paperlean/env_additions.sh`). Under plain `lake` (and default `paperlean build`),
nothing installs a handler and `socketFor` returns `none`.
-/

namespace Lake.PaperLean.ServerHook

public abbrev SocketFn := System.FilePath → Array (String × Option String) → BaseIO (Option String)

initialize handler : IO.Ref (Option SocketFn) ← IO.mkRef none

public def install (f : SocketFn) : BaseIO Unit :=
  handler.set (some f)

public def clear : BaseIO Unit :=
  handler.set none

public def socketFor (lean : System.FilePath) (env : Array (String × Option String)) :
    BaseIO (Option String) := do
  if let some f ← handler.get then
    f lean env
  else
    return none

end Lake.PaperLean.ServerHook
