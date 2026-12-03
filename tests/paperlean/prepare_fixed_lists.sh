# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The built modules that a preparation lists of a package (`Lake.PaperLean.Prepare`, `prepareIn`: the lists that it
# hashes and hands to `PrepareOptions.onInputsFixed`) are that preparation's own, passed through it: two preparations
# of the same package overlapping in one process (as the mid-build preparations of two builds in a process) do not
# share them. The first, in workspace `one`, is held once it has hashed (`Dep.B1`, `Dep.B2`); meanwhile `Dep.B3` is
# built and the second, in workspace `two`, prepares the same package to completion (three modules); released, the
# first compiles and evaluates exactly the two modules that it hashed. Deterministic: the script holds the first
# preparation in its own hook.
# The lists of the retained packages are taken at the same time: in workspace `three`, a preparation of `dep2` alone
# (its dependency `plug`, whose library Lake precompiles and loads as a plugin, retained from an earlier preparation)
# is held after hashing while `Plug.New` is built; its plugin check takes `plug`'s modules as they were listed then
# (`PAPERLEAN_PREPARE_LIST_EVENTS`): `Plug` and `Plug.Base`, not `Plug.New`.
cd "$TMP_DIR"
unset PAPERLEAN_DATA LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS PAPERLEAN_ACCELERATE PAPERLEAN_NO_NATIVE_PLATFORM
export PAPERLEAN_CACHE_DIR="$PWD/cache"
ROOT="$(pwd -P)"
mkdir -p dep/Dep one two
cat > dep/lakefile.toml <<'END'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
globs = ["Dep.+"]
END
printf 'def b1 : Nat := 1\n' > dep/Dep/B1.lean
printf 'import Dep.B1\ndef b2 : Nat := b1 + 1\n' > dep/Dep/B2.lean
printf 'import Dep.B2\ndef b3 : Nat := b2 + 1\n' > dep/Dep/B3.lean
cat > two/lakefile.toml <<'END'
name = "two"
defaultTargets = ["Two"]
[[require]]
name = "dep"
path = "../dep"
[[lean_lib]]
name = "Two"
END
printf 'def two : Nat := 2\n' > two/Two.lean
printf 'def one : Nat := 1\n' > one/OneLib.lean
cat > one/lakefile.lean <<'LEAN'
import Lake
import Lake.Load.Workspace
import Lake.PaperLean.Prepare
open Lake System
open Lake DSL
package one
require dep from "../dep"
lean_lib OneLib

private def names (mods : Array Lake.Module) : List String := mods.toList.map (·.name.toString)

private def logText (log : Lake.Log) : String := "\n".intercalate (log.entries.toList.map toString)

private def waitFor (what : String) (cond : IO Bool) : IO Unit := do
  for _ in [0:60000] do
    if ← cond then return
    IO.sleep 10
  throw <| IO.userError s!"timed out waiting for {what}"

script fixed do
  let ws ← getWorkspace
  let some dep := ws.packages.find? (·.baseName == `dep) | throw <| IO.userError "one: no package dep"
  let reached : IO.Ref (Option (List String)) ← IO.mkRef none
  let release ← IO.mkRef false
  let optsA : PaperLean.PrepareOptions := {
    packages := some #[dep], duringBuild := true, allowPartial := true, jobs := 2
    onInputsFixed := fun fixed => do
      reached.set (some (fixed.toList.flatMap fun (_, mods) => names mods))
      waitFor "the release" release.get }
  let a ← IO.asTask (prio := .dedicated) do
    return ← (Lake.LoggerIO.captureLog (PaperLean.prepare ws optsA) : BaseIO _)
  waitFor "the first preparation's hashing" do return (← reached.get).isSome || (← IO.hasFinished a)
  let some listed ← reached.get | do
    let r ← IO.wait a
    throw <| IO.userError s!"the first preparation ended before it hashed: {r.toOption.map (logText ·.2)}"
  unless listed == ["Dep.B1", "Dep.B2"] do throw <| IO.userError s!"the first preparation listed {listed}"
  -- (a module that the build finishes while the first preparation is held)
  let cp ← IO.Process.output { cmd := "cp", args := #["-a", "../b3/.", (dep.dir / ".lake" / "build").toString] }
  unless cp.exitCode == 0 do throw <| IO.userError s!"cp: {cp.stderr}"
  -- the second preparation, of the same package, in another workspace of this process, to completion
  let (ws2?, log2) ← (Lake.LoggerIO.captureLog (loadWorkspace { lakeEnv := ws.lakeEnv, wsDir := "../two" }) :
    BaseIO _)
  let some ws2 := ws2? | throw <| IO.userError s!"two did not load: {logText log2}"
  let some dep2 := ws2.packages.find? (·.baseName == `dep) | throw <| IO.userError "two: no package dep"
  let (codeB, logB) ← (Lake.LoggerIO.captureLog (PaperLean.prepare ws2
    { packages := some #[dep2], duringBuild := true, allowPartial := true, jobs := 2 }) : BaseIO _)
  unless codeB == some 0 do throw <| IO.userError s!"the second preparation failed: {logText logB}"
  release.set true
  let (codeA, logA) ← IO.ofExcept (← IO.wait a)
  unless codeA == some 0 do throw <| IO.userError s!"the first preparation failed: {logText logA}"
  return 0
LEAN

# dep with Dep.B1 and Dep.B2 built; the files of Dep.B3's build, set aside in b3
cd one
run lake build +Dep.B2
(cd "$ROOT/dep/.lake/build" && find . -type f | sort) > "$ROOT/before.txt"
run lake build +Dep.B3
(cd "$ROOT/dep/.lake/build" && find . -type f | sort) | comm -13 "$ROOT/before.txt" - > "$ROOT/b3.txt"
while read -r f; do
  mkdir -p "$ROOT/b3/$(dirname "$f")"
  mv "$ROOT/dep/.lake/build/$f" "$ROOT/b3/$f"
done < "$ROOT/b3.txt"
[ -f "$ROOT/b3/lib/lean/Dep/B3.olean" ] || fail "Dep.B3's build wrote no .olean: $(cat "$ROOT/b3.txt")"
(cd "$ROOT/two" && run lake build)

run lake run fixed
[ -f "$ROOT/dep/.lake/build/lib/lean/Dep/B3.olean" ] || fail "Dep.B3 was not built during the held preparation"
# one's native library of dep: the two modules hashed; two's: all three
python3 - "$ROOT" <<'EOF' || fail "the preparations' native libraries of dep differ from their lists"
import json, sys
root = sys.argv[1]
for ws, n in (("one", 2), ("two", 3)):
    d = json.load(open(f"{root}/{ws}/.lake/paperlean/env.json"))
    libs = [x for x in d["libs"] if x["pkg"] == "dep"]
    assert len(libs) == 1 and not libs[0].get("failed") and libs[0]["modules"] == n, (ws, libs)
EOF

# --- the retained precompiled dependency `plug` gains `Plug.New` while the preparation of `dep2` is held
cd "$ROOT"
mkdir -p plug/Plug dep2/Dep2 three events
cat > plug/lakefile.toml <<'END'
name = "plug"
defaultTargets = ["Plug"]
[[lean_lib]]
name = "Plug"
precompileModules = true
END
# (the library's root, through which Lake loads it as a plugin, imports `Plug.Base` only: `Plug.New` is a module of the
# library that is built only when asked for)
printf 'import Plug.Base\n' > plug/Plug.lean
printf 'def plugBase : Nat := 1\n' > plug/Plug/Base.lean
printf 'def plugNew : Nat := 2\n' > plug/Plug/New.lean
cat > dep2/lakefile.toml <<'END'
name = "dep2"
defaultTargets = ["Dep2"]
[[require]]
name = "plug"
path = "../plug"
[[lean_lib]]
name = "Dep2"
globs = ["Dep2.+"]
END
printf 'import Plug.Base\ndef d2 : Nat := plugBase\n' > dep2/Dep2/A.lean
printf 'def three : Nat := 3\n' > three/ThreeLib.lean
cat > three/lakefile.lean <<'LEAN'
import Lake
import Lake.PaperLean.Prepare
open Lake System
open Lake DSL
package three
require dep2 from "../dep2"
lean_lib ThreeLib

private def waitFor (what : String) (cond : IO Bool) : IO Unit := do
  for _ in [0:60000] do
    if ← cond then return
    IO.sleep 10
  throw <| IO.userError s!"timed out waiting for {what}"

script plugins do
  let ws ← getWorkspace
  let some dep2 := ws.packages.find? (·.baseName == `dep2) | throw <| IO.userError "three: no package dep2"
  let some plug := ws.packages.find? (·.baseName == `plug) | throw <| IO.userError "three: no package plug"
  let reached ← IO.mkRef false
  let release ← IO.mkRef false
  let opts : PaperLean.PrepareOptions := {
    packages := some #[dep2], duringBuild := true, allowPartial := true, jobs := 2
    onInputsFixed := fun _ => do
      reached.set true
      waitFor "the release" release.get }
  let a ← IO.asTask (prio := .dedicated) do
    return ← (Lake.LoggerIO.captureLog (PaperLean.prepare ws opts) : BaseIO _)
  waitFor "the preparation's hashing" do return (← reached.get) || (← IO.hasFinished a)
  unless ← reached.get do throw <| IO.userError "the preparation of dep2 ended before it hashed"
  -- (`Plug.New`, a module of the retained package, finished while the preparation is held)
  let cp ← IO.Process.output { cmd := "cp", args := #["-a", "../plugnew/.", (plug.dir / ".lake" / "build").toString] }
  unless cp.exitCode == 0 do throw <| IO.userError s!"cp: {cp.stderr}"
  release.set true
  let (code, log) ← IO.ofExcept (← IO.wait a)
  unless code == some 0 do
    throw <| IO.userError s!"the preparation of dep2 failed: {"\n".intercalate (log.entries.toList.map toString)}"
  return 0
LEAN
cd three
run lake build +Dep2.A +Plug.Base
(cd "$ROOT/plug/.lake/build" && find . -type f | sort) > "$ROOT/plug-before.txt"
run lake build +Plug.New
(cd "$ROOT/plug/.lake/build" && find . -type f | sort) | comm -13 "$ROOT/plug-before.txt" - > "$ROOT/plugnew.txt"
while read -r f; do
  mkdir -p "$ROOT/plugnew/$(dirname "$f")"
  mv "$ROOT/plug/.lake/build/$f" "$ROOT/plugnew/$f"
done < "$ROOT/plugnew.txt"
[ -f "$ROOT/plugnew/lib/lean/Plug/New.olean" ] || fail "Plug.New's build wrote no .olean: $(cat "$ROOT/plugnew.txt")"
# (an earlier preparation of all packages, which `plug`'s data is retained from)
run lake paperlean prepare
python3 - "$ROOT" <<'PY' || fail "plug has no native entry to retain"
import json, sys
d = json.load(open(f"{sys.argv[1]}/three/.lake/paperlean/env.json"))
assert any(x["pkg"] == "plug" for x in d["libs"]), d["libs"]
PY
run env PAPERLEAN_PREPARE_LIST_EVENTS="$ROOT/events" lake run plugins
[ -f "$ROOT/plug/.lake/build/lib/lean/Plug/New.olean" ] || fail "Plug.New was not built during the held preparation"
python3 - "$ROOT" <<'PY' || fail "the held preparation's plugin check listed plug after it resumed"
import glob, json, sys
files = glob.glob(f"{sys.argv[1]}/events/plugins-*.json")
assert len(files) == 1, files
lists = dict((k, v) for k, v in json.load(open(files[0])))
assert "Plug.Base" in lists.get("plug", []) and "Plug.New" not in lists["plug"], lists
assert "dep2" in lists, lists
PY
