# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `paperlean env` (no-command formats/exit codes/identity/stale handling and command passthrough):
# 1. Unprepared workspace: exit 1, empty stdout; command warns on stderr and runs plain lake env; --strict exits 1.
# 2. Prepared workspace: default lines, -0 (NUL), --json print ONLY prepared-data variables with absolute paths
#    and PAPERLEAN_DATA_ID; matches PAPERLEAN_ACCELERATE=1 lake env; PAPERLEAN_DATA_ID stable while unchanged.
# 3. Command passthrough: arguments (including flags starting with `-`) and non-zero exit codes pass through.
# 4. Stale workspace (chmod on dependency .olean, missing image, corrupt env.json):
#    exit 1 (stale) / exit 2 (corrupt env.json / bad flags) with empty stdout; never prints stale variables;
#    command mode strips inherited stale vars and warns on stderr.
# 5. Re-prepare changes PAPERLEAN_DATA_ID when underlying data changes.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA PAPERLEAN_DATA_ID LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
ROOT="$(pwd -P)"
export PAPERLEAN_CACHE_DIR="$ROOT/cache"

mkdir -p "$ROOT/ws/.lake/packages/dep"
cat > "$ROOT/ws/.lake/packages/dep/lakefile.toml" <<'END'
name = "dep"
defaultTargets = ["Dep"]
[[lean_lib]]
name = "Dep"
END
cat > "$ROOT/ws/.lake/packages/dep/Dep.lean" <<'END'
module
public section
@[expose] def depVal : Nat := 101
end
END
(cd "$ROOT/ws/.lake/packages/dep" && lake build Dep >/dev/null)

cat > "$ROOT/ws/lakefile.toml" <<'END'
name = "app"
defaultTargets = ["App"]
[[require]]
name = "dep"
path = ".lake/packages/dep"
[[lean_lib]]
name = "App"
END
cat > "$ROOT/ws/App.lean" <<'END'
module
public import Dep
public section
theorem appThm : depVal = 101 := rfl
end
END

cd "$ROOT/ws"

# 1. Unprepared workspace: exit 1, empty stdout.
set +e
lake paperlean env >"$ROOT/unprep.out" 2>"$ROOT/unprep.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "unprepared env expected exit 1, got $rc"
[ ! -s "$ROOT/unprep.out" ] || fail "unprepared env wrote to stdout: $(cat "$ROOT/unprep.out")"

set +e
lake paperlean env --json >"$ROOT/unprep_j.out" 2>"$ROOT/unprep_j.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "unprepared env --json expected exit 1, got $rc"
[ ! -s "$ROOT/unprep_j.out" ] || fail "unprepared env --json wrote to stdout"

# Unprepared with --strict + command: exits 1 without running command.
set +e
lake paperlean env --strict true >"$ROOT/unprep_s.out" 2>"$ROOT/unprep_s.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "unprepared env --strict expected exit 1, got $rc"

# Unprepared with command: warns on stderr and runs plain lake env (with LEAN_PATH, no stale vars).
lake paperlean env sh -c 'printf "LP=%s PACK=%s DATA=%s ID=%s\n" "${LEAN_PATH:-}" "${LEAN_OLEAN_PACK:-}" "${PAPERLEAN_DATA:-}" "${PAPERLEAN_DATA_ID:-}"' \
  >"$ROOT/unprep_cmd.out" 2>"$ROOT/unprep_cmd.err" || fail "unprepared env <cmd> failed"
grep -q "warning:" "$ROOT/unprep_cmd.err" || fail "unprepared env <cmd> did not warn on stderr"
grep -q "LP=.*/dep/.lake/build/lib/lean" "$ROOT/unprep_cmd.out" || fail "unprepared env <cmd> missing LEAN_PATH"
grep -q "PACK= DATA= ID=$" "$ROOT/unprep_cmd.out" || fail "unprepared env <cmd> leaked prepared vars: $(cat "$ROOT/unprep_cmd.out")"

# Bad flags: exit 2, empty stdout.
for bad in "--bogus" "-0 --json" "-0 true" "--"; do
  set +e
  # shellcheck disable=SC2086
  lake paperlean env $bad >"$ROOT/bad.out" 2>"$ROOT/bad.err"
  rc=$?
  set -e
  [ "$rc" -eq 2 ] || fail "bad args '$bad' expected exit 2, got $rc"
  [ ! -s "$ROOT/bad.out" ] || fail "bad args '$bad' wrote to stdout"
done

# 2. Prepare and check all 3 formats + equivalence to PAPERLEAN_ACCELERATE=1 lake env.
run lake paperlean prepare --no-native

lake paperlean env >"$ROOT/env_lines.out" 2>"$ROOT/env_lines.err" || fail "env lines failed"
lake paperlean env -0 >"$ROOT/env_nul.out" 2>"$ROOT/env_nul.err" || fail "env -0 failed"
lake paperlean env --json >"$ROOT/env_json.out" 2>"$ROOT/env_json.err" || fail "env --json failed"
PAPERLEAN_ACCELERATE=1 lake env env -0 >"$ROOT/lake_acc.out" || fail "PAPERLEAN_ACCELERATE=1 lake env failed"
lake paperlean env env -0 >"$ROOT/pl_cmd_env.out" 2>"$ROOT/pl_cmd_env.err" || fail "paperlean env env -0 failed"

python3 -I - "$ROOT/env_lines.out" "$ROOT/env_nul.out" "$ROOT/env_json.out" "$ROOT/lake_acc.out" "$ROOT/pl_cmd_env.out" <<'PY'
import json, os, sys

def parse_lines(p):
    out = {}
    for line in open(p, "r").read().splitlines():
        k, v = line.split("=", 1)
        out[k] = v
    return out

def parse_nul(p):
    raw = open(p, "rb").read()
    assert raw.endswith(b"\x00"), "NUL format must be NUL-terminated"
    out = {}
    for rec in raw.split(b"\x00")[:-1]:
        k, v = rec.decode().split("=", 1)
        out[k] = v
    return out

lines = parse_lines(sys.argv[1])
nul = parse_nul(sys.argv[2])
js = json.loads(open(sys.argv[3]).read())
lake_acc = parse_nul(sys.argv[4])
pl_cmd = parse_nul(sys.argv[5])

assert lines == nul == js, (lines, nul, js)
allowed = {"LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS", "PAPERLEAN_DATA", "PAPERLEAN_DATA_ID"}
assert set(lines).issubset(allowed), f"unexpected keys: {set(lines) - allowed}"
assert "LEAN_PATH" not in lines, "no-command env must not print LEAN_PATH"
assert "LEAN_OLEAN_PACK" in lines and "LEAN_IMPORT_IMAGE" in lines and "PAPERLEAN_DATA" in lines
assert "PAPERLEAN_DATA_ID" in lines and len(lines["PAPERLEAN_DATA_ID"]) >= 16

for k in ("LEAN_OLEAN_PACK", "LEAN_IMPORT_IMAGE", "PAPERLEAN_NATIVE_LIBS", "PAPERLEAN_DATA"):
    if k in lines:
        for part in lines[k].split(":"):
            assert os.path.isabs(part), f"non-absolute path for {k}: {part}"
        assert lake_acc.get(k) == lines[k], f"{k} mismatch vs PAPERLEAN_ACCELERATE=1 lake env: {lake_acc.get(k)} != {lines[k]}"
        assert pl_cmd.get(k) == lines[k], f"{k} mismatch in paperlean env <cmd>"

assert pl_cmd.get("PAPERLEAN_DATA_ID") == lines["PAPERLEAN_DATA_ID"]
assert pl_cmd.get("LEAN_PATH") == lake_acc.get("LEAN_PATH"), "LEAN_PATH mismatch in paperlean env <cmd>"
print("ENV-COMPARE-OK", lines["PAPERLEAN_DATA_ID"])
PY

ID1="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["PAPERLEAN_DATA_ID"])' "$ROOT/env_json.out")"
# Stability check: calling again gives identical PAPERLEAN_DATA_ID.
lake paperlean env --json >"$ROOT/env_json2.out"
ID2="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["PAPERLEAN_DATA_ID"])' "$ROOT/env_json2.out")"
[ "$ID1" = "$ID2" ] || fail "PAPERLEAN_DATA_ID not stable: $ID1 vs $ID2"

# 3. Command argument passthrough (including `-0` and `--json` after command) and non-zero exit code.
out_args="$(lake paperlean env sh -c 'printf "%s|%s|%s" "$1" "$2" "$3"' _ -0 --json "hello world")"
[ "$out_args" = "-0|--json|hello world" ] || fail "arg passthrough failed: $out_args"

set +e
lake paperlean env -- sh -c 'exit 42'
rc=$?
set -e
[ "$rc" -eq 42 ] || fail "exit code passthrough expected 42, got $rc"

# 4. Stale detection: chmod on dependency .olean invalidates env (exit 1, empty stdout).
chmod a-w "$ROOT/ws/.lake/packages/dep/.lake/build/lib/lean/Dep.olean"
set +e
lake paperlean env -0 >"$ROOT/stale.out" 2>"$ROOT/stale.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "stale (chmod) env expected exit 1, got $rc"
[ ! -s "$ROOT/stale.out" ] || fail "stale env wrote to stdout!"

# Stale command mode must strip inherited prepared vars and warn on stderr.
LEAN_OLEAN_PACK="/stale/pack" PAPERLEAN_DATA="/stale/data" PAPERLEAN_DATA_ID="staleid" \
  lake paperlean env sh -c 'printf "PACK=%s DATA=%s ID=%s\n" "${LEAN_OLEAN_PACK:-}" "${PAPERLEAN_DATA:-}" "${PAPERLEAN_DATA_ID:-}"' \
  >"$ROOT/stale_cmd.out" 2>"$ROOT/stale_cmd.err" || fail "stale env <cmd> failed"
grep -q "warning:" "$ROOT/stale_cmd.err" || fail "stale env <cmd> did not warn"
[ "$(cat "$ROOT/stale_cmd.out")" = "PACK= DATA= ID=" ] || fail "stale env <cmd> leaked vars: $(cat "$ROOT/stale_cmd.out")"

chmod u+w "$ROOT/ws/.lake/packages/dep/.lake/build/lib/lean/Dep.olean"
run lake paperlean prepare --no-native

# 4b. Dependency source removal while built artifacts remain -> exit 1, empty stdout, --strict refuses,
#     and recovery both on restoring source and on re-prepare.
lake paperlean env --json >"$ROOT/dep_before.json"
mv "$ROOT/ws/.lake/packages/dep/Dep.lean" "$ROOT/Dep.lean.removed"
for flag in "--json" "-0"; do
  set +e
  lake paperlean env "$flag" >"$ROOT/dep_src.out" 2>"$ROOT/dep_src.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "deleted Dep.lean ($flag): expected exit 1, got $rc"
  [ ! -s "$ROOT/dep_src.out" ] || fail "deleted Dep.lean ($flag): expected empty stdout"
done
rm -f "$ROOT/dep_src_marker"
set +e
lake paperlean env --strict -- touch "$ROOT/dep_src_marker" >"$ROOT/dep_src_strict.out" 2>"$ROOT/dep_src_strict.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "deleted Dep.lean --strict: expected exit 1, got $rc"
[ ! -e "$ROOT/dep_src_marker" ] || fail "deleted Dep.lean --strict executed command"

# Restoring Dep.lean restores the exact valid environment.
mv "$ROOT/Dep.lean.removed" "$ROOT/ws/.lake/packages/dep/Dep.lean"
lake paperlean env --json >"$ROOT/dep_restored.json"
cmp -s "$ROOT/dep_before.json" "$ROOT/dep_restored.json" || fail "restoring Dep.lean changed env --json"

# Removing Dep.lean and re-preparing recovers; restoring Dep.lean afterwards invalidates until re-prepared.
mv "$ROOT/ws/.lake/packages/dep/Dep.lean" "$ROOT/Dep.lean.removed"
run lake paperlean prepare --no-native
lake paperlean env --json >"$ROOT/dep_reprep.json"
lake paperlean env -0 >"$ROOT/dep_reprep.nul"
[ -s "$ROOT/dep_reprep.json" ] && [ -s "$ROOT/dep_reprep.nul" ] || fail "re-prepare after Dep.lean removal failed env"
mv "$ROOT/Dep.lean.removed" "$ROOT/ws/.lake/packages/dep/Dep.lean"
set +e
lake paperlean env --json >"$ROOT/dep_reappear.out" 2>"$ROOT/dep_reappear.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "reappeared Dep.lean: expected exit 1, got $rc"
[ ! -s "$ROOT/dep_reappear.out" ] || fail "reappeared Dep.lean wrote to stdout"
run lake paperlean prepare --no-native

# 4c. Toolchain pack member staleness: chmod u-w on isolated copy of lib/lean/Init.olean -> exit 1,
#     empty stdout for --json and -0, --strict refuses, and re-prepare recovers while Init.olean stays read-only.
ORIG_SYSROOT="$(lean --print-prefix)"
TC_COPY="$ROOT/tc_shadow"
python3 -I - "$ORIG_SYSROOT" "$TC_COPY" <<'PY'
import os, shutil, sys
src, dst = sys.argv[1], sys.argv[2]
os.makedirs(os.path.join(dst, "lib", "lean"), exist_ok=True)
for name in os.listdir(src):
    if name == "lib":
        continue
    os.symlink(os.path.join(src, name), os.path.join(dst, name))
src_lib = os.path.join(src, "lib")
for name in os.listdir(src_lib):
    if name == "lean":
        continue
    os.symlink(os.path.join(src_lib, name), os.path.join(dst, "lib", name))
src_lean = os.path.join(src_lib, "lean")
dst_lean = os.path.join(dst, "lib", "lean")
for root, dirs, files in os.walk(src_lean):
    rel = os.path.relpath(root, src_lean)
    out_dir = dst_lean if rel == "." else os.path.join(dst_lean, rel)
    os.makedirs(out_dir, exist_ok=True)
    for f in files:
        sp = os.path.join(root, f)
        dp = os.path.join(out_dir, f)
        if rel == "." and f == "Init.olean":
            shutil.copy2(sp, dp)
        else:
            os.symlink(sp, dp)
PY
TC_WS="$ROOT/tcws"
mkdir -p "$TC_WS/.lake/packages/dep"
cp -R "$ROOT/ws/.lake/packages/dep/." "$TC_WS/.lake/packages/dep/"
cp "$ROOT/ws/lakefile.toml" "$ROOT/ws/App.lean" "$TC_WS/"
(
  cd "$TC_WS"
  export LAKE_OVERRIDE_LEAN=1
  export LEAN_SYSROOT="$TC_COPY"
  run lake paperlean prepare --no-native
  python3 -I - "$TC_COPY/lib/lean" <<'PY'
import json, sys
env = json.load(open(".lake/paperlean/env.json"))
tc = env.get("toolchain")
assert tc, "expected toolchain pack in env.json"
PY
  lake paperlean env --json >"$ROOT/tc_before.json"
  TC_ID1="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["PAPERLEAN_DATA_ID"])' "$ROOT/tc_before.json")"
  chmod u-w "$TC_COPY/lib/lean/Init.olean"
  for flag in "--json" "-0"; do
    set +e
    lake paperlean env "$flag" >"$ROOT/tc_stale.out" 2>"$ROOT/tc_stale.err"
    rc=$?
    set -e
    [ "$rc" -eq 1 ] || fail "chmod stdlib Init.olean ($flag): expected exit 1, got $rc"
    [ ! -s "$ROOT/tc_stale.out" ] || fail "chmod stdlib Init.olean ($flag): expected empty stdout"
  done
  rm -f "$ROOT/tc_marker"
  set +e
  lake paperlean env --strict -- touch "$ROOT/tc_marker" >"$ROOT/tc_strict.out" 2>"$ROOT/tc_strict.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "chmod stdlib Init.olean --strict: expected exit 1, got $rc"
  [ ! -e "$ROOT/tc_marker" ] || fail "chmod stdlib Init.olean --strict executed command"
  # Recovery after re-prepare (with Init.olean still read-only).
  run lake paperlean prepare --no-native
  lake paperlean env --json >"$ROOT/tc_after.json"
  lake paperlean env -0 >"$ROOT/tc_after.nul"
  [ -s "$ROOT/tc_after.json" ] && [ -s "$ROOT/tc_after.nul" ] || fail "toolchain re-prepare recovery empty"
  TC_ID2="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["PAPERLEAN_DATA_ID"])' "$ROOT/tc_after.json")"
  [ "$TC_ID1" != "$TC_ID2" ] || fail "PAPERLEAN_DATA_ID unchanged after toolchain chmod + re-prepare"
  chmod u+w "$TC_COPY/lib/lean/Init.olean"
)
# 5. Re-prepare changes PAPERLEAN_DATA_ID after dep changes.
cat > "$ROOT/ws/.lake/packages/dep/Dep.lean" <<'END'
module
public section
@[expose] def depVal : Nat := 202
end
END
(cd "$ROOT/ws/.lake/packages/dep" && lake build Dep >/dev/null)
run lake paperlean prepare --no-native
lake paperlean env --json >"$ROOT/env_json3.out"
ID3="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["PAPERLEAN_DATA_ID"])' "$ROOT/env_json3.out")"
[ "$ID1" != "$ID3" ] || fail "PAPERLEAN_DATA_ID did not change after dependency rebuild + re-prepare"

# 6. Prepared root module deletion and base-plus-delta precedence.
RWS="$ROOT/rootws"
mkdir -p "$RWS"
cat > "$RWS/lakefile.toml" <<'END'
name = "rootfix"
defaultTargets = ["App", "Other"]
[[lean_lib]]
name = "App"
[[lean_lib]]
name = "Other"
END
printf 'module\npublic def value : Nat := 42\n' > "$RWS/App.lean"
printf 'module\npublic def otherVal : Nat := 7\n' > "$RWS/Other.lean"
(
  cd "$RWS"
  run lake build App Other
  run lake paperlean prepare --all --no-native
  python3 -I - <<'PY'
import json
p = json.load(open(".lake/paperlean/env.json"))["packs"]
assert any(s.endswith("/root.paperlean") for s in p), f"expected root.paperlean in {p}"
PY
  lake paperlean env --json > "$ROOT/r_before.json"
  [ -s "$ROOT/r_before.json" ] || fail "root baseline env --json empty"

  # 6a. Delete prepared root .olean while leaving App.lean in place -> exit 1, empty stdout, strict refuses cmd.
  rm .lake/build/lib/lean/App.olean
  for flag in "" "-0" "--json"; do
    set +e
    if [ -n "$flag" ]; then
      lake paperlean env "$flag" > "$ROOT/r_del.out" 2> "$ROOT/r_del.err"
    else
      lake paperlean env > "$ROOT/r_del.out" 2> "$ROOT/r_del.err"
    fi
    rc=$?
    set -e
    [ "$rc" -eq 1 ] || fail "deleted root .olean ($flag): expected exit 1, got $rc"
    [ ! -s "$ROOT/r_del.out" ] || fail "deleted root .olean ($flag): expected empty stdout, got $(cat "$ROOT/r_del.out")"
  done
  rm -f "$ROOT/r_strict_ran"
  set +e
  lake paperlean env --strict -- sh -c "echo ran > '$ROOT/r_strict_ran'" > "$ROOT/r_strict.out" 2> "$ROOT/r_strict.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "deleted root .olean --strict: expected exit 1, got $rc"
  [ ! -e "$ROOT/r_strict_ran" ] || fail "deleted root .olean --strict executed command"

  # Recovery after rebuild and re-prepare.
  run lake build App
  run lake paperlean prepare --all --no-native
  lake paperlean env --json > "$ROOT/r_recov.json"
  [ -s "$ROOT/r_recov.json" ] || fail "root recovery env --json empty"

  # 6b. Base-plus-delta precedence: refresh App into delta, verify valid, then test:
  #     - reverting App.olean to the base-pack version while delta is active (delta precedence -> exit 1),
  #     - deleting delta-shadowed App.olean (-> exit 1, --strict does not run),
  #     - deleting base-only Other.olean (-> exit 1), plus recovery.
  cp -p .lake/build/lib/lean/App.olean "$ROOT/App.base.olean"
  printf 'module\npublic def value : Nat := 43\n' > "$RWS/App.lean"
  run lake paperlean build --prepare
  python3 -I - <<'PY'
import json
p = json.load(open(".lake/paperlean/env.json"))["packs"]
assert any(s.endswith(".delta.paperlean") for s in p) and any(s.endswith("/root.paperlean") for s in p), p
PY
  lake paperlean env --json > "$ROOT/r_delta_ok.json"
  [ -s "$ROOT/r_delta_ok.json" ] || fail "root base+delta env --json empty"

  # Revert App.olean to base version while delta has newer App -> delta takes precedence -> exit 1, empty stdout.
  cp -p .lake/build/lib/lean/App.olean "$ROOT/App.delta.olean"
  cp -p "$ROOT/App.base.olean" .lake/build/lib/lean/App.olean
  set +e
  lake paperlean env --json > "$ROOT/r_delta_rev.out" 2> "$ROOT/r_delta_rev.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "reverted App.olean against delta: expected exit 1, got $rc"
  [ ! -s "$ROOT/r_delta_rev.out" ] || fail "reverted App.olean against delta wrote to stdout"
  cp -p "$ROOT/App.delta.olean" .lake/build/lib/lean/App.olean

  # Delete delta-shadowed App.olean -> exit 1, empty stdout, strict refuses cmd.
  rm .lake/build/lib/lean/App.olean
  set +e
  lake paperlean env --json > "$ROOT/r_delta_del_app.out" 2> "$ROOT/r_delta_del_app.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "deleted delta App.olean: expected exit 1, got $rc"
  [ ! -s "$ROOT/r_delta_del_app.out" ] || fail "deleted delta App.olean wrote to stdout"
  rm -f "$ROOT/r_delta_strict_ran"
  set +e
  lake paperlean env --strict -- sh -c "echo ran > '$ROOT/r_delta_strict_ran'" > /dev/null 2>&1
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "deleted delta App.olean --strict: expected exit 1, got $rc"
  [ ! -e "$ROOT/r_delta_strict_ran" ] || fail "deleted delta App.olean --strict executed command"

  # Rebuild App & refresh delta; then delete base-only Other.olean -> exit 1, empty stdout.
  run lake paperlean build --prepare
  lake paperlean env --json > "$ROOT/r_delta_ok2.json"
  [ -s "$ROOT/r_delta_ok2.json" ] || fail "root base+delta env --json after App rebuild empty"
  rm .lake/build/lib/lean/Other.olean
  set +e
  lake paperlean env --json > "$ROOT/r_delta_del_other.out" 2> "$ROOT/r_delta_del_other.err"
  rc=$?
  set -e
  [ "$rc" -eq 1 ] || fail "deleted base Other.olean with delta active: expected exit 1, got $rc"
  [ ! -s "$ROOT/r_delta_del_other.out" ] || fail "deleted base Other.olean with delta active wrote to stdout"

  # Final recovery after rebuilding Other and re-preparing.
  run lake build Other
  run lake paperlean prepare --all --no-native
  lake paperlean env --json > "$ROOT/r_final_ok.json"
  [ -s "$ROOT/r_final_ok.json" ] || fail "root final recovery env --json empty"
)

# 7. Native manifest validation: valid native prepare succeeds; mutating or clearing `native` in
#    env.json while `libs` stays valid must exit non-zero with empty stdout and refuse `--strict`.
NWS="$ROOT/natws"
mkdir -p "$NWS/.lake/packages/ndep"
cat > "$NWS/.lake/packages/ndep/lakefile.toml" <<'END'
name = "ndep"
defaultTargets = ["NDep"]
[[lean_lib]]
name = "NDep"
END
cat > "$NWS/.lake/packages/ndep/NDep.lean" <<'END'
module
public section
@[expose] def ndepVal (n : Nat) : Nat := n + 42
end
END
cat > "$NWS/lakefile.toml" <<'END'
name = "natapp"
defaultTargets = ["NApp"]
[[require]]
name = "ndep"
path = ".lake/packages/ndep"
[[lean_lib]]
name = "NApp"
END
printf 'module\npublic import NDep\n' > "$NWS/NApp.lean"
(
  cd "$NWS"
  run lake build NApp
  run lake paperlean prepare --all -j 2
  python3 -I - <<'PY'
import json
d = json.load(open(".lake/paperlean/env.json"))
assert d.get("native") and d.get("libs"), f"expected native library prepared, got {d}"
PY
  lake paperlean env --json > "$ROOT/nat_before.json"
  lake paperlean env -0 > "$ROOT/nat_before.nul"
  [ -s "$ROOT/nat_before.json" ] && [ -s "$ROOT/nat_before.nul" ] || fail "native baseline env empty"
  python3 -I - "$ROOT/nat_before.json" <<'PY'
import json, os, sys
d = json.load(open(sys.argv[1]))
nl = d.get("PAPERLEAN_NATIVE_LIBS", "")
assert nl, f"missing PAPERLEAN_NATIVE_LIBS in {d}"
for p in nl.split(":"):
    assert os.path.isfile(p), f"exported native manifest missing: {p}"
PY
  rm -f "$ROOT/nat_ok_marker"
  lake paperlean env --strict -- touch "$ROOT/nat_ok_marker" || fail "valid native --strict failed"
  [ -f "$ROOT/nat_ok_marker" ] || fail "valid native --strict did not run command"

  # 7a. Point d.native[0] at a nonexistent sibling manifest while d.libs remains valid.
  cp .lake/paperlean/env.json "$ROOT/nat_env.orig.json"
  python3 -I - <<'PY'
import json, pathlib
p = pathlib.Path(".lake/paperlean/env.json")
d = json.loads(p.read_text())
d["native"][0] += ".absent"
p.write_text(json.dumps(d))
PY
  for flag in "" "-0" "--json"; do
    set +e
    if [ -n "$flag" ]; then
      lake paperlean env "$flag" > "$ROOT/nat_bad.out" 2> "$ROOT/nat_bad.err"
    else
      lake paperlean env > "$ROOT/nat_bad.out" 2> "$ROOT/nat_bad.err"
    fi
    rc=$?
    set -e
    [ "$rc" -ne 0 ] || fail "mismatched native manifest ($flag): expected nonzero exit, got 0"
    [ ! -s "$ROOT/nat_bad.out" ] || fail "mismatched native manifest ($flag): wrote to stdout: $(cat "$ROOT/nat_bad.out")"
  done
  rm -f "$ROOT/nat_bad_marker"
  set +e
  lake paperlean env --strict -- touch "$ROOT/nat_bad_marker" > "$ROOT/nat_bad_strict.out" 2> "$ROOT/nat_bad_strict.err"
  rc=$?
  set -e
  [ "$rc" -ne 0 ] || fail "mismatched native manifest --strict: expected nonzero exit, got 0"
  [ ! -e "$ROOT/nat_bad_marker" ] || fail "mismatched native manifest --strict executed command"

  # 7b. Clearing d.native while d.libs still lists a valid library must also be rejected.
  python3 -I - "$ROOT/nat_env.orig.json" <<'PY'
import json, pathlib, sys
d = json.loads(pathlib.Path(sys.argv[1]).read_text())
d["native"] = []
pathlib.Path(".lake/paperlean/env.json").write_text(json.dumps(d))
PY
  set +e
  lake paperlean env --json > "$ROOT/nat_empty.out" 2> "$ROOT/nat_empty.err"
  rc=$?
  set -e
  [ "$rc" -ne 0 ] || fail "cleared native list: expected nonzero exit, got 0"
  [ ! -s "$ROOT/nat_empty.out" ] || fail "cleared native list wrote to stdout"

  # Recovery after re-prepare.
  run lake paperlean prepare --all -j 2
  lake paperlean env --json > "$ROOT/nat_recov.json"
  [ -s "$ROOT/nat_recov.json" ] || fail "native recovery env --json empty"
)

# 8. Corrupt env.json -> exit 2, empty stdout.
printf '{corrupt json' > "$ROOT/ws/.lake/paperlean/env.json"
set +e
lake paperlean env --json >"$ROOT/corrupt.out" 2>"$ROOT/corrupt.err"
rc=$?
set -e
[ "$rc" -eq 2 ] || fail "corrupt env.json expected exit 2, got $rc"
[ ! -s "$ROOT/corrupt.out" ] || fail "corrupt env.json wrote to stdout"
