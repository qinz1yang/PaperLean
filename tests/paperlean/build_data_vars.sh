# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# The prepared data's variables of a build (`LEAN_OLEAN_PACK`, `LEAN_IMPORT_IMAGE`, `PAPERLEAN_NATIVE_LIBS`,
# `PAPERLEAN_DATA`; `Lake.PaperLean.BuildData`, `Session.dataVars`, `buildDataVars`) reach every `lean` that the
# build starts as one value, all four explicitly, and are those of the workspace being built: two prepared
# workspaces A and B are loaded in one process, A then B (loading B sets B's variables in the process), and built,
# A then B; each build's compile child gets exactly the values that `lake env` gives in that workspace alone, its
# own data directory, nothing of the other workspace's. In A's build a launch whose environment was decided before
# a mid-build publication starts with all of A's values (a child checks the entire tuple), a launch after it with
# all of the new ones, and the process environment does not change. Variables that the user set win: with
# `LEAN_OLEAN_PACK` set by the user, both builds give exactly that. Deterministic: the script holds the launch.
cd "$TMP_DIR"
unset PAPERLEAN_DATA LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
export PAPERLEAN_ACCELERATE=1
export PAPERLEAN_CACHE_DIR="$PWD/cache"
ROOT="$(pwd -P)"
mkdir -p dep wa wb driver out out-user
cat > dep/lakefile.toml <<'END'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
END
printf 'def dep : Nat := 1\n' > dep/Dep.lean
for w in a b; do
  W=$(printf %s "$w" | tr a-z A-Z)
  cat > "w$w/lakefile.toml" <<END
name = "w$w"
defaultTargets = ["Lib$W"]
[[require]]
name = "dep"
path = "../dep"
[[lean_lib]]
name = "Lib$W"
END
  printf 'import Dep\ndef lib%s : Nat := dep\n' "$W" > "w$w/Lib$W.lean"
  (cd "$ROOT/w$w" && run lake build && run lake paperlean prepare)
  # (independently of the process below: the variables of the workspace alone, as `lake env` sets them)
  (cd "$ROOT/w$w" && lake env env) | grep -E '^(LEAN_OLEAN_PACK|LEAN_IMPORT_IMAGE|PAPERLEAN_NATIVE_LIBS|PAPERLEAN_DATA)=' \
    > "$ROOT/expect-w$w.txt" || true
  grep -q "^PAPERLEAN_DATA=" "$ROOT/expect-w$w.txt" || fail "w$w has no prepared data: $(cat "$ROOT/expect-w$w.txt")"
done
cat > driver/lakefile.lean <<'LEAN'
import Lake
import Lake.Load.Workspace
import Lake.PaperLean.BuildData
open Lake System
open Lake DSL
package driver

private def names : Array String := #["LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS", "PAPERLEAN_DATA"]

-- The four variables, as a child started with the environment `env` has them, into `file`.
private def record (env : Array (String × Option String)) (file : FilePath) : IO Unit := do
  let o ← IO.Process.output { cmd := "env", env }
  let lines := (o.stdout.splitOn "\n").filter fun l => names.any fun n => l.startsWith s!"{n}="
  IO.FS.writeFile file (String.join (lines.map (· ++ "\n")))

-- The four variables as this process has them, into `file`.
private def recordProcess (file : FilePath) : IO Unit := do
  let mut text := ""
  for n in names do
    if let some v ← IO.getEnv n then text := text ++ s!"{n}={v}\n"
  IO.FS.writeFile file text

private def load (dir : FilePath) : ScriptM Workspace := do
  let ws ← getWorkspace
  let (ws?, log) ← (Lake.LoggerIO.captureLog (loadWorkspace { lakeEnv := ws.lakeEnv, wsDir := dir }) : BaseIO _)
  let some w := ws? | throw <| IO.userError s!"{dir} did not load: {"\n".intercalate (log.entries.toList.map toString)}"
  return w

private def buildA (out : FilePath) (publish : Bool) : FetchM (Job Unit) := do
  let ctx ← getBuildContext
  -- (a launch decides its environment before the publication and starts after it)
  let held ← PaperLean.BuildData.leanEnvFor ctx
  for n in names do
    unless held.any (·.1 == n) do error s!"the build's environment leaves {n} to inheritance"
  recordProcess (out / "process-before.txt")
  if publish then
    PaperLean.BuildData.publishDataVarsFor ctx (names.map fun n => (n, some s!"t1-{n}"))
  record held (out / "A.txt")
  record (← PaperLean.BuildData.leanEnvFor ctx) (out / "A-after.txt")
  recordProcess (out / "process-after.txt")
  return Job.pure ()

private def buildB (out : FilePath) : FetchM (Job Unit) := do
  record (← PaperLean.BuildData.leanEnvFor (← getBuildContext)) (out / "B.txt")
  return Job.pure ()

script order (args) do
  let [a, b, out, publish] := args | throw <| IO.userError "usage: order <A> <B> <out> <publish>"
  let wa ← load a
  let wb ← load b
  wa.runBuild (buildA out (publish == "publish"))
  wb.runBuild (buildB out)
  return 0
LEAN
(cd driver && run lake run order "$ROOT/wa" "$ROOT/wb" "$ROOT/out" publish)
# the user's own variable: kept, for both builds
(cd driver && run env LEAN_OLEAN_PACK="$ROOT/user.paperlean" lake run order "$ROOT/wa" "$ROOT/wb" "$ROOT/out-user" no)
python3 - "$ROOT" <<'EOF' || fail "a build's compiles got other data variables than its workspace's"
import os, sys
root = sys.argv[1]
names = ["LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS", "PAPERLEAN_DATA"]
def parse(path):
    d = {}
    for l in open(path):
        l = l.rstrip("\n")
        if "=" in l:
            k, v = l.split("=", 1)
            d[k] = v
    return d
def norm(v, base):
    return ":".join(os.path.realpath(os.path.join(base, x)) for x in v.split(":"))
def same(got, exp, base, what):
    for n in names:
        g = norm(got[n], base) if n in got else None
        e = norm(exp[n], base) if n in exp else None
        assert g == e, f"{what}: {n} is {g}, expected {e}"
for ws, rec in (("wa", "A.txt"), ("wb", "B.txt")):
    base = f"{root}/{ws}"
    got = parse(f"{root}/out/{rec}")
    same(got, parse(f"{root}/expect-{ws}.txt"), base, f"{ws}'s build")
    assert norm(got["PAPERLEAN_DATA"], base) == os.path.realpath(f"{base}/.lake/paperlean"), (ws, got)
    other = "wb" if ws == "wa" else "wa"
    assert not any(f"/{other}/" in norm(v, base) for v in got.values()), (ws, got)
# after the publication: all of the new values; this process's environment unchanged (B's, loaded last)
after = parse(f"{root}/out/A-after.txt")
assert after == {n: f"t1-{n}" for n in names}, after
assert parse(f"{root}/out/process-before.txt") == parse(f"{root}/out/process-after.txt")
same(parse(f"{root}/out/process-before.txt"), parse(f"{root}/expect-wb.txt"), f"{root}/wb", "the process")
# the user's own `LEAN_OLEAN_PACK`, and nothing prepared
for rec in ("A.txt", "B.txt"):
    got = parse(f"{root}/out-user/{rec}")
    assert got == {"LEAN_OLEAN_PACK": f"{root}/user.paperlean"}, (rec, got)
print("data variables are the workspace's own")
EOF
