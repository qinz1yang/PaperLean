# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Tests `paperlean build --official-heartbeats`:
# 1. Real Lake artifact-cache round trip from PaperLean with no heartbeat sidecar (`synthetic: true`
#    trace): reported `unknown` (NOT skipped as official!), and honors both `=recheck` and `=rebuild`
#    (where `=rebuild` bypasses the artifact cache and genuinely recompiles with heartbeat recording).
# 2. Per-declaration heartbeat records under `.lake/paperlean-heartbeats.paperlean/<mod>-<hash>.json`
#    (never inside `.olean`), safe under concurrent compiles; unflagged modules report
#    `status: "below_threshold"`, `verification: "estimated"` (distinct from `"official_passed"`).
# 3. Wrong compiler rejection (fake stub and PaperLean's own `lean`), plus actual recheck child
#    runtime audit under poisoned `LD_LIBRARY_PATH=<paperlean>/lib/lean` (verifying `/proc/self/maps`,
#    `LEAN_SYSROOT`, `LD_LIBRARY_PATH`, `LEAN_PATH`, and absence of `Lean.PaperLean`), plus v2->v3
#    cached verdict invalidation.
# 4. Per-declaration attribution + small-PaperLean-cost native timeout (`#hb_tiny_native`), plus
#    early import error (`posLine < firstDeclLine`) and unpositioned failure (`posLine == 0`) both
#    reporting flagged declarations as `"not_verified"`.
# 5. Exact mode (`--official-heartbeats=exact` and `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`) checks
#    every module independently of flags — including empty records (`decls: []`) and unlimited
#    `maxHeartbeats 0` intervals.
# 6. Incremental reuse, tampered `officialCompilerId` invalidation, missing official toolchain error,
#    changed dependency trace-hash renewal, and root unknown-origin handling.
# 7. Heartbeat publication safety: collision retry against a pre-existing attempt-0 temp name
#    (`O_EXCL` preserves pre-existing temp file), and unwritable destination fails the compile
#    instead of silently succeeding or accepting an older same-key record.
# 8. `paperlean clean` removes `.lake/paperlean-heartbeats.paperlean`.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA PAPERLEAN_DATA_ID LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
unset PAPERLEAN_HEARTBEATS PAPERLEAN_HEARTBEATS_FILE PAPERLEAN_HEARTBEATS_KEY PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE
unset PAPERLEAN_NO_ARTIFACT_CACHE PAPERLEAN_TEST_RECHECK_AUDIT
unset LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE LAKE_RESTORE_ARTIFACTS LAKE_NO_CACHE
ROOT="$(pwd -P)"
HB_CAN_CACHE=0
if [ "$(uname -s)" = "Linux" ] && [ "$(uname -m)" = "x86_64" ]; then
  HB_CAN_CACHE=1
fi
export HB_CAN_CACHE
export PAPERLEAN_CACHE_DIR="$ROOT/cache"

# Locate official Lean v4.36.0 for the real official re-check (fallback to ELAN_HOME if not set).
OFFICIAL_LEAN="${PAPERLEAN_OFFICIAL_LEAN:-}"
if [ -z "$OFFICIAL_LEAN" ]; then
  if [ -n "${OFFICIAL_LEAN_TOOLCHAIN:-}" ] && [ -x "$OFFICIAL_LEAN_TOOLCHAIN/bin/lean" ]; then
    OFFICIAL_LEAN="$OFFICIAL_LEAN_TOOLCHAIN/bin/lean"
  elif [ -x "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
    OFFICIAL_LEAN="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean"
  fi
fi
[ -x "$OFFICIAL_LEAN" ] || fail "official Lean v4.36.0 not found (set PAPERLEAN_OFFICIAL_LEAN or OFFICIAL_LEAN_TOOLCHAIN)"
export PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN"

PL_LEAN="$(command -v lean)"
PL_PREFIX="$(python3 -I -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$("$PL_LEAN" --print-prefix)")"
OFF_PREFIX="$(python3 -I -c 'import os,sys; print(os.path.realpath(sys.argv[1]))' "$(env -u LD_LIBRARY_PATH -u DYLD_LIBRARY_PATH -u LEAN_SYSROOT -u LEAN_PATH "$OFFICIAL_LEAN" --print-prefix)")"

# Dependency 1 (`hbdep`): pre-evaluated `bigList` costs ~0 hb in PaperLean's native library vs
# ~160k+ hb in official's interpreter; also provides `#hb_audit_recheck` to inspect the actual
# official recheck child's loaded shared libraries and search paths.
mkdir -p "$ROOT/ws/.lake/packages/hbdep"
cat > "$ROOT/ws/.lake/packages/hbdep/lakefile.toml" <<'END'
name = "hbdep"
defaultTargets = ["HbDep"]
[[lean_lib]]
name = "HbDep"
END
cat > "$ROOT/ws/.lake/packages/hbdep/HbDep.lean" <<'END'
import Lean
open Lean Elab Command

namespace HbDep

def bigList : List Nat := (List.range 80000).map (· + 1)

def localWork (n : Nat) : Nat :=
  ((List.range n).map (· + 1)).foldl (· + ·) 0

elab "#hb_check " n:num : command => do
  liftCoreM do
    let k := if (← getEnv).header.mainModule.isAnonymous then 0 else n.getNat
    let a := localWork k
    let b := if k > 0 then bigList.length else 0
    if a + b == 0 then
      throwError "unexpected"
    Core.checkMaxHeartbeats "hb_check"

elab "#hb_tiny_native" : command => do
  liftCoreM do
    let flag := !(← getEnv).header.mainModule.isAnonymous
    let b := if flag then bigList.length else 0
    if b == 0 then
      throwError "unexpected"
    Core.checkMaxHeartbeats "hb_tiny_native"

elab "hb_tiny_native_tac" : tactic => do
  let flag := !(← getEnv).header.mainModule.isAnonymous
  let b := if flag then bigList.length else 0
  if b == 0 then
    throwError "unexpected"
  Core.checkMaxHeartbeats "hb_tiny_native_tac"
  Lean.Elab.Tactic.evalTactic (← `(tactic| trivial))

elab "#hb_pass_work " n:num : command => do
  liftCoreM do
    let k := if (← getEnv).header.mainModule.isAnonymous then 0 else n.getNat
    let a := localWork k
    if a == 0 && k > 0 then
      throwError "unexpected"
    Core.checkMaxHeartbeats "hb_pass_work"

elab "#hb_audit_recheck" : command => do
  if (← IO.getEnv "PAPERLEAN_HEARTBEATS_FILE").isNone then
    if let some outPath ← IO.getEnv "PAPERLEAN_TEST_RECHECK_AUDIT" then
      let sysroot := (← IO.getEnv "LEAN_SYSROOT").getD ""
      let ldPath := (← IO.getEnv "LD_LIBRARY_PATH").getD ""
      let dyldPath := (← IO.getEnv "DYLD_LIBRARY_PATH").getD ""
      let sp ← Lean.searchPathRef.get
      let plMod ← match ← (Lean.findOLean `Lean.PaperLean).toBaseIO with
        | .ok p => if ← p.pathExists then pure p.toString else pure "MISSING"
        | .error _ => pure "MISSING"
      let maps ← match ← (IO.FS.readFile "/proc/self/maps").toBaseIO with
        | .ok s => pure s
        | .error _ => pure ""
      let soLines := (maps.splitOn "\n").filter fun l =>
        l.contains "libleanshared" || l.contains "libInit_shared"
      let text :=
        s!"SYSROOT={sysroot}\nLD_LIBRARY_PATH={ldPath}\nDYLD_LIBRARY_PATH={dyldPath}\n" ++
        s!"LEAN_PATH={sp.toString}\nPAPERLEAN_MOD={plMod}\n" ++
        ("\n".intercalate (soLines.map fun l => s!"MAP={l}")) ++ "\n"
      IO.FS.writeFile outPath text

def depConst : Nat := 1

end HbDep
END

# Dependency 2 (`olddep`): simulates a dependency built locally by an older PaperLean (`synthetic: false`,
# no heartbeat record in `.lake/paperlean-heartbeats.paperlean`).
mkdir -p "$ROOT/ws/.lake/packages/olddep"
cat > "$ROOT/ws/.lake/packages/olddep/lakefile.toml" <<'END'
name = "olddep"
defaultTargets = ["OldDep"]
[[lean_lib]]
name = "OldDep"
END
cat > "$ROOT/ws/.lake/packages/olddep/OldDep.lean" <<'END'
namespace OldDep
def oldConst : Nat := 7
end OldDep
END
(cd "$ROOT/ws/.lake/packages/olddep" && lake build OldDep >/dev/null)

# Dependency 3 (`earlydep`): used for early-import / unpositioned failure attribution tests.
mkdir -p "$ROOT/ws/.lake/packages/earlydep"
cat > "$ROOT/ws/.lake/packages/earlydep/lakefile.toml" <<'END'
name = "earlydep"
defaultTargets = ["EarlyDep"]
[[lean_lib]]
name = "EarlyDep"
END
cat > "$ROOT/ws/.lake/packages/earlydep/EarlyDep.lean" <<'END'
namespace EarlyDep
def earlyVal : Nat := 42
end EarlyDep
END
(cd "$ROOT/ws/.lake/packages/earlydep" && lake build EarlyDep >/dev/null)

# 1. REAL Lake artifact-cache round trip from PaperLean with NO heartbeat sidecar:
#    Build HbDep with PaperLean into LAKE_CACHE_DIR, delete its build dir, then restore it via Lake's
#    artifact cache (`Module.lean:1260` writes `synthetic: true` in HbDep.trace with no heartbeat record).
LAKE_CACHE="$ROOT/lake-cache"
mkdir -p "$LAKE_CACHE"
(cd "$ROOT/ws/.lake/packages/hbdep" && \
  LAKE_CACHE_DIR="$LAKE_CACHE" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  lake build HbDep >/dev/null)
rm -rf "$ROOT/ws/.lake/packages/hbdep/.lake/build"
(cd "$ROOT/ws/.lake/packages/hbdep" && \
  LAKE_CACHE_DIR="$LAKE_CACHE" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  lake build HbDep >/dev/null)

python3 -I - "$ROOT/ws/.lake/packages/hbdep/.lake/build/lib/lean/HbDep.trace" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
d = json.load(open(sys.argv[1]))
assert d.get("synthetic") is True, f"expected synthetic:true from real Lake artifact cache restore, got {d}"
print("STEP1-REAL-CACHE-ROUNDTRIP-SYNTHETIC-OK")
PY

# Root workspace with multiple modules for concurrency, provenance, empty/unlimited, and near-limit tests.
mkdir -p "$ROOT/ws/HbApp"
cat > "$ROOT/ws/lakefile.toml" <<'END'
name = "hbapp"
defaultTargets = ["HbApp"]
[[require]]
name = "hbdep"
path = ".lake/packages/hbdep"
[[require]]
name = "olddep"
path = ".lake/packages/olddep"
[[require]]
name = "earlydep"
path = ".lake/packages/earlydep"
[[lean_lib]]
name = "HbApp"
END

cat > "$ROOT/ws/HbApp/A.lean" <<'END'
import HbDep
import OldDep
def valA : Nat := HbDep.depConst + OldDep.oldConst + 1
END
cat > "$ROOT/ws/HbApp/B.lean" <<'END'
import HbDep
def valB : Nat := HbDep.depConst + 2
END
cat > "$ROOT/ws/HbApp/C.lean" <<'END'
import HbDep
def valC : Nat := HbDep.depConst + 3
END
cat > "$ROOT/ws/HbApp/Empty.lean" <<'END'
import HbDep
-- intentionally contains no declarations (records decls = [])
END
cat > "$ROOT/ws/HbApp/Unlimited.lean" <<'END'
import HbDep
set_option maxHeartbeats 0 in
def unlimVal : Nat := HbDep.depConst + 99
END
cat > "$ROOT/ws/HbApp.lean" <<'END'
import HbApp.A
import HbApp.B
import HbApp.C
import HbApp.Empty
import HbApp.Unlimited
def allVals : Nat := valA + valB + valC + unlimVal
END

cd "$ROOT/ws"

# Prepare with native libraries so HbDep runs natively in PaperLean (and interpreted in official Lean).
run lake paperlean prepare

# 1a & 2. Parallel build + provenance:
#         HbDep was restored from a PaperLean-populated Lake artifact cache (`synthetic: true`, no sidecar).
#         It MUST be reported as `unknown` (NOT skipped as official!), alongside OldDep and EarlyDep!
#         Recorded unflagged root modules MUST report `below_threshold` (`verification: "estimated"`), NEVER `ok`.
run lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep1.json"
[ -d ".lake/paperlean-heartbeats.paperlean" ] || fail "missing .lake/paperlean-heartbeats.paperlean"
if ls .lake/paperlean-heartbeats.paperlean/*.tmp.* >/dev/null 2>&1; then
  fail "leftover .tmp.* file in heartbeats/"
fi
python3 -I - "$ROOT/rep1.json" ".lake/paperlean-heartbeats.paperlean" <<'PY'
import json, pathlib, sys
rep = json.load(open(sys.argv[1]))
hb_dir = pathlib.Path(sys.argv[2])
assert rep["format"] == 3 and rep["mode"] == "empirical", rep
assert rep["summary"]["checked"] == 6, rep["summary"]
assert rep["summary"]["belowThreshold"] == 6, rep["summary"]
assert rep["summary"]["officialChecked"] == 0, rep["summary"]
assert rep["summary"]["officialPassed"] == 0, rep["summary"]
assert rep["summary"]["officialFailed"] == 0, rep["summary"]
assert rep["summary"]["unknown"] == 3, rep["summary"]
by_mod = {m["module"]: m for m in rep["modules"]}
for dep in ("HbDep", "OldDep", "EarlyDep"):
    assert by_mod[dep]["status"] == "unknown" and by_mod[dep]["verification"] == "none" and by_mod[dep]["isDependency"] is True, by_mod[dep]
for rootm in ("HbApp", "HbApp.A", "HbApp.B", "HbApp.C", "HbApp.Empty", "HbApp.Unlimited"):
    assert by_mod[rootm]["status"] == "below_threshold" and by_mod[rootm]["verification"] == "estimated", by_mod[rootm]
recs = [p for p in hb_dir.glob("*.json") if p.name != "official-heartbeats.json" and not p.name.endswith(".verdict.json")]
assert len(recs) >= 6, recs
print("STEP1-2-SYNTHETIC-UNKNOWN-AND-ESTIMATED-OK")
PY

# Explicit empty-record (`decls: []`) check: in empirical mode reports `below_threshold`/`estimated`
# with `recordedDecls == 0`, while in exact mode (`=exact` and threshold 0) it runs official Lean.
EMPTY_REC="$(ls .lake/paperlean-heartbeats.paperlean/HbApp.Empty-*.json | grep -v '\.verdict\.json$' | head -n 1)"
python3 -I - "$EMPTY_REC" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
p = sys.argv[1]
d = json.load(open(p))
d["decls"] = []
json.dump(d, open(p, "w"))
PY
run lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_empty_emp.json"
python3 -I - "$ROOT/rep_empty_emp.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
em = [m for m in rep["modules"] if m["module"] == "HbApp.Empty"][0]
assert em["status"] == "below_threshold" and em["verification"] == "estimated" and em["recordedDecls"] == 0, em
print("STEP1A-EMPTY-RECORD-EMPIRICAL-OK")
PY

# 1b. Unknown cache-restored dependency honors `=recheck` (actually checked by official Lean).
run lake paperlean build --official-heartbeats=recheck --official-heartbeats-report "$ROOT/rep_dep_recheck.json"
python3 -I - "$ROOT/rep_dep_recheck.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
assert rep["summary"]["unknown"] == 0, rep["summary"]
assert rep["summary"]["officialChecked"] == 3, rep["summary"]
assert rep["summary"]["officialPassed"] == 3, rep["summary"]
by_mod = {m["module"]: m for m in rep["modules"]}
for dep in ("HbDep", "OldDep", "EarlyDep"):
    assert by_mod[dep]["status"] == "official_passed" and by_mod[dep]["verification"] == "official", by_mod[dep]
    assert by_mod[dep]["cached"] is False and by_mod[dep]["officialCompilerId"], by_mod[dep]
print("STEP1B-CACHE-DEP-RECHECK-OK")
PY

# 1c. Unknown cache-restored dependency ALSO honors `=rebuild` EVEN WITH LAKE_ARTIFACT_CACHE=true active!
#     Remove verdicts and run `=rebuild` with LAKE_CACHE_DIR & LAKE_ARTIFACT_CACHE=true set;
#     `HbDep` MUST genuinely recompile with PaperLean (NOT re-fetch from LAKE_CACHE_DIR!) and produce a record.
rm -f .lake/paperlean-heartbeats.paperlean/*-*.verdict.json
LAKE_CACHE_DIR="$LAKE_CACHE" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  run lake paperlean build --official-heartbeats=rebuild --official-heartbeats-report "$ROOT/rep_dep_rebuild.json"
python3 -I - "$ROOT/rep_dep_rebuild.json" "$ROOT/ws/.lake/packages/hbdep/.lake/build/lib/lean/HbDep.trace" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
tr = json.load(open(sys.argv[2]))
assert tr.get("synthetic") is False, f"expected real PaperLean rebuild (synthetic:false), got {tr}"
assert rep["summary"]["unknown"] == 0, rep["summary"]
by_mod = {m["module"]: m for m in rep["modules"]}
for dep in ("HbDep", "OldDep", "EarlyDep"):
    assert by_mod[dep]["status"] == "below_threshold" and by_mod[dep]["verification"] == "estimated", by_mod[dep]
    assert by_mod[dep]["recordedDecls"] > 0, by_mod[dep]
print("STEP1C-CACHE-DEP-REBUILD-OK")
PY

# Re-prepare after rebuilding deps so prepared data (and native lib for HbDep) is fresh.
run lake paperlean prepare

# 3 & 4. Synthetic module with:
#    - Line 2 (`#hb_audit_recheck`): lowered maxHeartbeats -> flagged, audits actual official recheck child runtime!
#    - Line 5 (`#hb_pass_work 1000`): lowered maxHeartbeats -> flagged, PASSES in official Lean!
#    - Line 8 (`#hb_tiny_native`): lowered maxHeartbeats (100k raw), PaperLean uses < 1% (native pre-evaluated
#      `HbDep.bigList`), official Lean uses ~160k+ -> flagged (`lowered_max_heartbeats`), FAILS in official Lean!
DEP_OLEAN="$ROOT/ws/.lake/packages/hbdep/.lake/build/lib/lean/HbDep.olean"
DEP_STAT_BEFORE="$(stat -c '%i:%s:%Y:%Z' "$DEP_OLEAN")"

cat > "$ROOT/ws/HbApp/NearLimit.lean" <<'END'
import HbDep
set_option maxHeartbeats 100 in
#hb_audit_recheck

set_option maxHeartbeats 100 in
#hb_pass_work 1000

set_option maxHeartbeats 100 in
#hb_tiny_native

def nearOk : Nat := 1
END
cat > "$ROOT/ws/HbApp.lean" <<'END'
import HbApp.A
import HbApp.B
import HbApp.C
import HbApp.Empty
import HbApp.Unlimited
import HbApp.NearLimit
def allVals : Nat := valA + valB + valC + unlimVal + nearOk
END

# 3a. Wrong compiler #1: fake `exit 0` stub MUST be rejected and write NO cached verdict.
cat > "$ROOT/fake_lean.sh" <<'EOF'
#!/bin/sh
exit 0
EOF
chmod +x "$ROOT/fake_lean.sh"
set +e
PAPERLEAN_OFFICIAL_LEAN="$ROOT/fake_lean.sh" \
  lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_fake.json" \
  >"$ROOT/fake.out" 2>"$ROOT/fake.err"
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "fake_lean.sh was accepted as official Lean!"
if ls .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json >/dev/null 2>&1; then
  fail "fake_lean.sh left a cached verdict!"
fi

# 3b. Wrong compiler #2: passing PaperLean's own `lean` binary MUST be rejected!
set +e
PAPERLEAN_OFFICIAL_LEAN="$PL_LEAN" \
  lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_pl_as_off.json" \
  >"$ROOT/ploff.out" 2>"$ROOT/ploff.err"
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "PaperLean binary was accepted as official Lean!"
grep -qi "PaperLean" "$ROOT/ploff.err" || fail "expected PaperLean rejection message, got: $(cat "$ROOT/ploff.err")"
if ls .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json >/dev/null 2>&1; then
  fail "PaperLean-as-official left a cached verdict!"
fi
echo "STEP3-WRONG-COMPILER-REJECTED-OK"

# 3c & 4. Real verified official Lean v4.36.0 WITH POISONED LD_LIBRARY_PATH=<paperlean>/lib/lean:
#   - Verifies actual recheck child's loaded shared libraries (`/proc/self/maps`), `LEAN_SYSROOT`,
#     `LD_LIBRARY_PATH`, `LEAN_PATH`, and absence of `Lean.PaperLean`!
#   - Verifies HbDep is NOT rebuilt!
#   - Verifies per-decl verdicts: lines 2 & 5 -> `official_passed`, line 8 -> `official_failed` (`isHeartbeatTimeout`).
AUDIT_FILE="$ROOT/recheck_child_audit.txt"
rm -f "$AUDIT_FILE"
set +e
LD_LIBRARY_PATH="$PL_PREFIX/lib/lean:${LD_LIBRARY_PATH:-}" \
DYLD_LIBRARY_PATH="$PL_PREFIX/lib/lean:${DYLD_LIBRARY_PATH:-}" \
PAPERLEAN_TEST_RECHECK_AUDIT="$AUDIT_FILE" \
  lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_fail.json" \
  >"$ROOT/fail.out" 2>"$ROOT/fail.err"
rc=$?
set -e
[ -f "$ROOT/rep_fail.json" ] || fail "rep_fail.json missing (rc=$rc); out=$(cat "$ROOT/fail.out") err=$(cat "$ROOT/fail.err")"
[ "$rc" -eq 1 ] || fail "expected exit 1 when flagged declaration fails official Lean, got $rc"
[ -f "$AUDIT_FILE" ] || fail "actual official recheck child did not write $AUDIT_FILE"
DEP_STAT_AFTER="$(stat -c '%i:%s:%Y:%Z' "$DEP_OLEAN")"
[ "$DEP_STAT_BEFORE" = "$DEP_STAT_AFTER" ] || fail "official re-check modified/rebuilt dependency"

python3 -I - "$ROOT/rep_fail.json" "$AUDIT_FILE" "$PL_PREFIX" "$OFF_PREFIX" "$(uname -s)" <<'PY'
import json, os, sys
rep = json.load(open(sys.argv[1]))
audit_lines = open(sys.argv[2]).read().splitlines()
pl_pfx = os.path.realpath(sys.argv[3])
off_pfx = os.path.realpath(sys.argv[4])
uname_s = sys.argv[5]

kv = {}
maps = []
for line in audit_lines:
    if line.startswith("MAP="):
        maps.append(line[4:])
    elif "=" in line:
        k, v = line.split("=", 1)
        kv[k] = v

# 1. Verify actual recheck child's sysroot, search paths, and loaded libraries!
sysroot = os.path.realpath(kv["SYSROOT"])
assert sysroot == off_pfx and sysroot != pl_pfx, (sysroot, off_pfx, pl_pfx)
assert kv["PAPERLEAN_MOD"] == "MISSING", f"official recheck child saw Lean.PaperLean: {kv}"
lean_path_entries = [os.path.realpath(p) for p in kv["LEAN_PATH"].split(os.pathsep) if p]
assert any(p == os.path.join(off_pfx, "lib", "lean") for p in lean_path_entries), lean_path_entries
assert not any(p == pl_pfx or p.startswith(pl_pfx + os.sep) for p in lean_path_entries), (lean_path_entries, pl_pfx)

if uname_s == "Linux":
    ld_entries = [os.path.realpath(p) for p in kv["LD_LIBRARY_PATH"].split(os.pathsep) if p]
    assert ld_entries and ld_entries[0] == os.path.join(off_pfx, "lib", "lean"), ld_entries
    assert not any(p == pl_pfx or p.startswith(pl_pfx + os.sep) for p in ld_entries), (ld_entries, pl_pfx)
    so_paths = sorted({m.split()[-1] for m in maps if len(m.split()) >= 6 and m.split()[-1].startswith("/")})
    assert any("libleanshared" in p for p in so_paths), so_paths
    assert any("libInit_shared" in p for p in so_paths), so_paths
    for p in so_paths:
        rp = os.path.realpath(p)
        assert rp.startswith(off_pfx + os.sep), f"loaded library outside official prefix: {rp} (off={off_pfx}, pl={pl_pfx})"
        assert not rp.startswith(pl_pfx + os.sep), f"loaded PaperLean library in official child: {rp}"
print("STEP3C-ACTUAL-CHILD-RUNTIME-ISOLATED-OK")

# 2. Verify report schema and per-declaration verdicts!
assert rep["format"] == 3 and rep["officialCompilerId"], rep
assert rep["summary"]["officialFailed"] == 1, rep["summary"]
assert rep["summary"]["flagged"] >= 1, rep["summary"]
nl = [m for m in rep["modules"] if m["module"] == "HbApp.NearLimit"]
assert len(nl) == 1 and nl[0]["status"] == "official_failed" and nl[0]["verification"] == "official", nl
assert nl[0]["cached"] is False, nl
assert nl[0]["officialCompilerId"] == rep["officialCompilerId"], nl
fdecls = nl[0]["flaggedDecls"]
assert len(fdecls) == 2, fdecls
passed_d = [d for d in fdecls if d["officialStatus"] == "official_passed"]
failed_d = [d for d in fdecls if d["officialStatus"] == "official_failed"]
assert len(passed_d) == 1 and len(failed_d) == 1, fdecls
assert all(d["officialDiagnostics"] == [] for d in passed_d), passed_d
assert any(diag["isHeartbeatTimeout"] for diag in failed_d[0]["officialDiagnostics"]), failed_d
assert failed_d[0]["used"] * 1000 < failed_d[0]["max"] * 250, failed_d
assert failed_d[0]["reason"] == "lowered_max_heartbeats", failed_d
print("STEP4-PER-DECL-AND-TINY-NATIVE-OK")
PY

# 3d. Step 3c ran `#hb_audit_recheck` with PAPERLEAN_TEST_RECHECK_AUDIT set, which wrote an external
#     file outside tmpDir -> fail-closed tracer MUST decline to cache that side-effecting verdict!
if ls .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json >/dev/null 2>&1; then
  fail "side-effecting audit write unexpectedly cached a verdict!"
fi
# Now run without PAPERLEAN_TEST_RECHECK_AUDIT (pure, no external write) -> caches format-8 verdict,
# and a second identical run hits the cached verdict (`cached: true`), then v7 downgrade invalidates it!
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_pure_cache_fill.json" \
  >"$ROOT/purefill.out" 2>"$ROOT/purefill.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "pure official failure should exit 1, got $rc"
python3 -I - "$ROOT/rep_pure_cache_fill.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
nl = [m for m in rep["modules"] if m["module"] == "HbApp.NearLimit"][0]
assert nl["status"] == "official_failed" and nl["cached"] is False, nl
print("STEP3D-SIDE-EFFECT-NOT-CACHED-PURE-POPULATED-OK")
PY

set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_cached.json" \
  >"$ROOT/cached.out" 2>"$ROOT/cached.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "cached official failure should still exit 1, got $rc"
python3 -I - "$ROOT/rep_cached.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
nl = [m for m in rep["modules"] if m["module"] == "HbApp.NearLimit"][0]
assert nl["status"] == "official_failed" and nl["cached"] is _EXP_CACHED, nl
print("STEP3D-V9-CACHED-OK")
PY

if [ "$HB_CAN_CACHE" = "1" ]; then
VFILE="$(ls .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json | head -n 1)"
# Downgrade cached verdict to format 8 (legacy format without metadata/env/read-version binding) -> MUST be invalidated (`cached: false`)!
python3 -I - "$VFILE" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
p = sys.argv[1]
d = json.load(open(p))
assert d["format"] == 9 and d.get("invocationId") and d.get("observedInputsTracked") is True, d
d["format"] = 8
json.dump(d, open(p, "w"))
PY
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_v4_inv.json" \
  >"$ROOT/v4inv.out" 2>"$ROOT/v4inv.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "expected exit 1 after v8 invalidation, got $rc"
python3 -I - "$ROOT/rep_v4_inv.json" "$VFILE" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
v = json.load(open(sys.argv[2]))
nl = [m for m in rep["modules"] if m["module"] == "HbApp.NearLimit"][0]
assert nl["status"] == "official_failed" and nl["cached"] is False, nl
assert v["format"] == 9 and v.get("invocationId") and v.get("observedInputsTracked") is True, v
print("STEP3D-LEGACY-V8-INVALIDATED-OK")
PY

# Tampering with `officialCompilerId` in v3 verdict -> invalidated (`cached: false`).
python3 -I - "$VFILE" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
p = sys.argv[1]
d = json.load(open(p))
d["officialCompilerId"] = "tampered-id"
json.dump(d, open(p, "w"))
PY
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_tamper.json" \
  >"$ROOT/tamper.out" 2>"$ROOT/tamper.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "expected exit 1 after tampered verdict recheck, got $rc"
python3 -I - "$ROOT/rep_tamper.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
nl = [m for m in rep["modules"] if m["module"] == "HbApp.NearLimit"][0]
assert nl["status"] == "official_failed" and nl["cached"] is False, nl
print("STEP3D-TAMPER-INVALIDATED-OK")
PY
fi

# Swapping to a wrong compiler does NOT reuse the cached verdict.
set +e
PAPERLEAN_OFFICIAL_LEAN="$ROOT/fake_lean.sh" \
  lake paperlean build --official-heartbeats >"$ROOT/swap.out" 2>"$ROOT/swap.err"
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "wrong compiler should not reuse cached verdict"

# 4b. Early import error (`posLine < firstDeclLine`) and unpositioned failure (`posLine == 0`):
#     BOTH must report every flagged declaration as `"not_verified"` (never `official_passed` or `official_failed`)!
cat > "$ROOT/ws/HbApp/EarlyImport.lean" <<'END'
import EarlyDep
import HbDep
set_option maxHeartbeats 100 in
#hb_pass_work 500

set_option maxHeartbeats 100 in
def earlyCheck : Nat := EarlyDep.earlyVal + 1
END
# Build EarlyImport cleanly first (recording both flagged decls on lines 3 and 6).
run lake paperlean build HbApp.EarlyImport

# Case 4b-i: Early import error on line 1 (delete EarlyDep.olean so official Lean aborts at line 1).
EARLY_OLEAN="$ROOT/ws/.lake/packages/earlydep/.lake/build/lib/lean/EarlyDep.olean"
mv "$EARLY_OLEAN" "$ROOT/EarlyDep.olean.bak"
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_early_imp.json" HbApp.A \
  >"$ROOT/early.out" 2>"$ROOT/early.err"
rc=$?
set -e
mv "$ROOT/EarlyDep.olean.bak" "$EARLY_OLEAN"
[ "$rc" -eq 1 ] || fail "expected exit 1 on early import error, got $rc"
python3 -I - "$ROOT/rep_early_imp.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
ei = [m for m in rep["modules"] if m["module"] == "HbApp.EarlyImport"][0]
assert ei["status"] == "official_failed", ei
assert any(diag["posLine"] == 1 for diag in ei["officialDiagnostics"]), ei
assert len(ei["flaggedDecls"]) >= 2, ei
for d in ei["flaggedDecls"]:
    assert d["officialStatus"] == "not_verified", f"early import error misattributed decl: {d}"
print("STEP4B-EARLY-IMPORT-NOT-VERIFIED-OK")
PY

# Case 4b-ii: Unpositioned failure (`posLine == 0`, stderr-only error with no JSON source position):
# Add a separate `UnposLib` module, build it cleanly with two flagged decls, then add an invalid
# compiler flag (`--no-such-flag`) to `UnposLib`'s `moreLeanArgs` so official `lean` fails on stderr
# with `posLine == 0` while `HbApp.A` builds cleanly.
cat > "$ROOT/ws/UnposLib.lean" <<'END'
import HbDep
set_option maxHeartbeats 100 in
#hb_pass_work 500

set_option maxHeartbeats 100 in
def unposCheck : Nat := HbDep.depConst + 1
END
cp "$ROOT/ws/lakefile.toml" "$ROOT/lakefile.toml.bak"
cat >> "$ROOT/ws/lakefile.toml" <<'END'

[[lean_lib]]
name = "UnposLib"
END
run lake paperlean build UnposLib
cat > "$ROOT/ws/lakefile.toml" <<'END'
name = "hbapp"
defaultTargets = ["HbApp"]
[[require]]
name = "hbdep"
path = ".lake/packages/hbdep"
[[require]]
name = "olddep"
path = ".lake/packages/olddep"
[[require]]
name = "earlydep"
path = ".lake/packages/earlydep"
[[lean_lib]]
name = "HbApp"
[[lean_lib]]
name = "UnposLib"
moreLeanArgs = ["--no-such-flag"]
END
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_unpos.json" HbApp.A \
  >"$ROOT/unpos.out" 2>"$ROOT/unpos.err"
rc=$?
set -e
mv "$ROOT/lakefile.toml.bak" "$ROOT/ws/lakefile.toml"
rm -f "$ROOT/ws/UnposLib.lean" \
      .lake/build/lib/lean/UnposLib.* \
      .lake/build/ir/UnposLib.* \
      .lake/paperlean-heartbeats.paperlean/UnposLib-*
[ "$rc" -eq 1 ] || fail "expected exit 1 on unpositioned failure, got $rc"
python3 -I - "$ROOT/rep_unpos.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
ul = [m for m in rep["modules"] if m["module"] == "UnposLib"][0]
assert ul["status"] == "official_failed", ul
assert any(diag["posLine"] == 0 for diag in ul["officialDiagnostics"]), ul
assert len(ul["flaggedDecls"]) >= 2, ul
for d in ul["flaggedDecls"]:
    assert d["officialStatus"] == "not_verified", f"unpositioned failure misattributed decl: {d}"
print("STEP4B-UNPOSITIONED-NOT-VERIFIED-OK")
PY

# 4c. Same-line two-declaration attribution + ambiguous macro-span attribution:
#     (i) Two declarations on the exact same line (disjoint columns): only the failing one may be
#         `official_failed`; the passing one MUST NOT be marked `official_failed` (must be `official_passed`).
#     (ii) Two declarations expanded from a single macro sharing the exact same span: attribution is
#         ambiguous, so the passing declaration MUST be `not_verified` (never `official_failed`).
cat > "$ROOT/ws/HbApp/SameLine.lean" <<'END'
import HbDep
set_option maxHeartbeats 100 in theorem okSameLine : True := trivial set_option maxHeartbeats 100 in theorem badSameLine : True := by hb_tiny_native_tac
END
cat > "$ROOT/ws/HbApp/MacroAmbig.lean" <<'END'
import HbDep
macro "emit_two_same_span" a:ident b:ident : command => `(
  set_option maxHeartbeats 100 in theorem $a : True := trivial
  set_option maxHeartbeats 100 in theorem $b : True := by hb_tiny_native_tac
)
emit_two_same_span macroOk macroBad
END
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_sameline.json" \
  HbApp.SameLine HbApp.MacroAmbig >"$ROOT/sameline.out" 2>"$ROOT/sameline.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "expected exit 1 on SameLine/MacroAmbig official failure, got $rc"
python3 -I - "$ROOT/rep_sameline.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
sl = [m for m in rep["modules"] if m["module"] == "HbApp.SameLine"][0]
assert sl["status"] == "official_failed", sl
by_name = {d["name"]: d for d in sl["flaggedDecls"]}
assert "okSameLine" in by_name and "badSameLine" in by_name, by_name
assert by_name["okSameLine"]["line"] == by_name["badSameLine"]["line"], by_name
assert by_name["okSameLine"]["col"] < by_name["badSameLine"]["col"], by_name
assert by_name["badSameLine"]["officialStatus"] == "official_failed", by_name
assert by_name["okSameLine"]["officialStatus"] == "official_passed", f"passing same-line decl misattributed: {by_name}"

ma = [m for m in rep["modules"] if m["module"] == "HbApp.MacroAmbig"][0]
assert ma["status"] == "official_failed", ma
m_by_name = {d["name"]: d for d in ma["flaggedDecls"]}
assert "macroOk" in m_by_name and "macroBad" in m_by_name, m_by_name
assert m_by_name["macroOk"]["officialStatus"] == "not_verified", f"ambiguous macroOk misattributed: {m_by_name}"
assert m_by_name["macroBad"]["officialStatus"] == "not_verified", f"ambiguous macroBad misattributed: {m_by_name}"
print("STEP4C-SAME-LINE-AND-AMBIGUOUS-ATTRIBUTION-OK")
PY
rm -f "$ROOT/ws/HbApp/SameLine.lean" "$ROOT/ws/HbApp/MacroAmbig.lean" \
      .lake/build/lib/lean/HbApp/SameLine.* .lake/build/ir/HbApp/SameLine.* \
      .lake/paperlean-heartbeats.paperlean/HbApp.SameLine-* \
      .lake/build/lib/lean/HbApp/MacroAmbig.* .lake/build/ir/HbApp/MacroAmbig.* \
      .lake/paperlean-heartbeats.paperlean/HbApp.MacroAmbig-*

# Remove EarlyImport artifacts so subsequent checks focus on the main targets.
rm -f "$ROOT/ws/HbApp/EarlyImport.lean" \
      .lake/build/lib/lean/HbApp/EarlyImport.* \
      .lake/build/ir/HbApp/EarlyImport.* \
      .lake/paperlean-heartbeats.paperlean/HbApp.EarlyImport-*

# 5. Exact mode (`--official-heartbeats=exact` AND `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`):
#    5a. Replace NearLimit's heartbeat record with an EMPTY record (`decls: []`).
#        BOTH `--official-heartbeats=exact` AND `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0` MUST STILL
#        run official Lean on NearLimit and catch its timeout!
NL_REC="$(ls .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.json | grep -v '\.verdict\.json$' | head -n 1)"
cp "$NL_REC" "$ROOT/nl_rec.bak"
rm -f .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json
python3 -I - "$NL_REC" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
p = sys.argv[1]
d = json.load(open(p))
d["decls"] = []
json.dump(d, open(p, "w"))
PY

set +e
lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/rep_exact_empty_fail.json" \
  >"$ROOT/exf.out" 2>"$ROOT/exf.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "exact mode bypassed empty record on failing NearLimit (rc=$rc)"

rm -f .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json
set +e
PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0 \
  lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_zero_empty_fail.json" \
  >"$ROOT/zf.out" 2>"$ROOT/zf.err"
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "threshold=0 bypassed empty record on failing NearLimit (rc=$rc)"
mv "$ROOT/nl_rec.bak" "$NL_REC"

python3 -I - "$ROOT/rep_exact_empty_fail.json" "$ROOT/rep_zero_empty_fail.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
for p in sys.argv[1:]:
    rep = json.load(open(p))
    assert rep["mode"] == "exact" and rep["thresholdPermille"] == 0, rep
    by_mod = {m["module"]: m for m in rep["modules"]}
    assert by_mod["HbApp.NearLimit"]["status"] == "official_failed" and by_mod["HbApp.NearLimit"]["verification"] == "official", by_mod["HbApp.NearLimit"]
    assert by_mod["HbApp.Empty"]["status"] == "official_passed" and by_mod["HbApp.Empty"]["verification"] == "official", by_mod["HbApp.Empty"]
    assert by_mod["HbApp.Unlimited"]["status"] == "official_passed" and by_mod["HbApp.Unlimited"]["verification"] == "official", by_mod["HbApp.Unlimited"]
    assert rep["summary"]["belowThreshold"] == 0, rep["summary"]
print("STEP5-EXACT-MODE-EMPTY-AND-UNLIMITED-OK")
PY

# 5b. Missing official toolchain when a flagged module needs verification -> clear error.
rm -f .lake/paperlean-heartbeats.paperlean/HbApp.NearLimit-*.verdict.json
set +e
PAPERLEAN_OFFICIAL_LEAN="$ROOT/missing_official_lean" \
  lake paperlean build --official-heartbeats >"$ROOT/miss.out" 2>"$ROOT/miss.err"
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "expected error when official Lean is missing"
grep -q "does not exist\|not installed" "$ROOT/miss.err" || fail "missing clear error message: $(cat "$ROOT/miss.err")"

# 6. Fix NearLimit so it passes both PaperLean and official Lean, then verify weakLeanArgs cache binding
#    and changed-dependency record renewal.
cat > "$ROOT/ws/HbApp/NearLimit.lean" <<'END'
import HbDep
def nearOk : Nat := HbDep.depConst + 10
END
run lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_ok.json"

# 6a. weakLeanArgs cache binding: cache an exact official pass on `WeakArgLib`, verify cached=true
#     on repeat, then add `weakLeanArgs = ["-DmaxHeartbeats=1"]` alone (same Lake `traceHash`!)
#     and verify `cached == false`, `status == "official_failed"`, `rc == 1`, and heartbeat timeout!
cat > "$ROOT/ws/WeakArgLib.lean" <<'END'
import HbDep
#hb_pass_work 2000
def weakArgVal : Nat := HbDep.depConst + 1
END
cp "$ROOT/ws/lakefile.toml" "$ROOT/lakefile_weak.toml.bak"
cat >> "$ROOT/ws/lakefile.toml" <<'END'

[[lean_lib]]
name = "WeakArgLib"
END
run lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/rep_weak_pass1.json" WeakArgLib
run lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/rep_weak_pass2.json" WeakArgLib
WEAK_HASH_BEFORE="$(python3 -I - "$ROOT/rep_weak_pass1.json" "$ROOT/rep_weak_pass2.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
r1 = json.load(open(sys.argv[1]))
r2 = json.load(open(sys.argv[2]))
m1 = [m for m in r1["modules"] if m["module"] == "WeakArgLib"][0]
m2 = [m for m in r2["modules"] if m["module"] == "WeakArgLib"][0]
assert m1["status"] == "official_passed" and m1["cached"] is False, m1
assert m2["status"] == "official_passed" and m2["cached"] is _EXP_CACHED, m2
assert m1["traceHash"] == m2["traceHash"] and m1["traceHash"], (m1, m2)
print(m1["traceHash"])
PY
)"
# Lower `-DmaxHeartbeats=1` through `weakLeanArgs` ALONE (excluded from Lake's build trace!).
cat >> "$ROOT/ws/lakefile.toml" <<'END'
weakLeanArgs = ["-DmaxHeartbeats=1"]
END
set +e
lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/rep_weak_fail.json" WeakArgLib \
  >"$ROOT/weakfail.out" 2>"$ROOT/weakfail.err"
rc=$?
set -e
mv "$ROOT/lakefile_weak.toml.bak" "$ROOT/ws/lakefile.toml"
rm -f "$ROOT/ws/WeakArgLib.lean" \
      .lake/build/lib/lean/WeakArgLib.* \
      .lake/build/ir/WeakArgLib.* \
      .lake/paperlean-heartbeats.paperlean/WeakArgLib-*
[ "$rc" -eq 1 ] || fail "weakLeanArgs -DmaxHeartbeats=1 reused stale cached pass (rc=$rc)!"
python3 -I - "$ROOT/rep_weak_fail.json" "$WEAK_HASH_BEFORE" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
prev_hash = sys.argv[2]
m = [m for m in rep["modules"] if m["module"] == "WeakArgLib"][0]
assert m["traceHash"] == prev_hash, f"expected unchanged traceHash for weakLeanArgs-only change: {m} vs {prev_hash}"
assert m["cached"] is False, f"weakLeanArgs change returned cached verdict: {m}"
assert m["status"] == "official_failed", f"expected official_failed with -DmaxHeartbeats=1: {m}"
assert any(d["isHeartbeatTimeout"] for d in m["officialDiagnostics"]), f"expected heartbeat timeout diag: {m}"
print("STEP6A-WEAK-LEAN-ARGS-INVALIDATED-OK")
PY
HASH_BEFORE="$(python3 -I -c 'import json,sys; r=json.load(open(sys.argv[1])); print([m["traceHash"] for m in r["modules"] if m["module"]=="HbApp.A"][0])' "$ROOT/rep_ok.json")"

sed -i 's/def depConst : Nat := 1/def depConst : Nat := 2/' "$ROOT/ws/.lake/packages/hbdep/HbDep.lean"
run lake paperlean build --official-heartbeats=rebuild --official-heartbeats-report "$ROOT/rep_renew.json" HbDep HbApp
HASH_AFTER="$(python3 -I -c 'import json,sys; r=json.load(open(sys.argv[1])); print([m["traceHash"] for m in r["modules"] if m["module"]=="HbApp.A"][0])' "$ROOT/rep_renew.json")"
[ "$HASH_BEFORE" != "$HASH_AFTER" ] || fail "changed dependency did not renew trace hash ($HASH_BEFORE)"
[ -f ".lake/paperlean-heartbeats.paperlean/HbApp.A-${HASH_AFTER}.json" ] || fail "missing renewed heartbeat record"
echo "STEP6-RENEWAL-OK"

# 6b. Root unknown-origin case: delete HbApp.B's heartbeat record (simulating older PaperLean build).
rm -f .lake/paperlean-heartbeats.paperlean/HbApp.B-*.json .lake/paperlean-heartbeats.paperlean/HbApp.B-*.verdict.json
run lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_unk.json"
python3 -I - "$ROOT/rep_unk.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
assert rep["summary"]["unknown"] == 1, rep["summary"]
b = [m for m in rep["modules"] if m["module"] == "HbApp.B"][0]
assert b["status"] == "unknown" and b["verification"] == "none", b
print("STEP6B-UNKNOWN-REPORT-OK")
PY

run lake paperlean build --official-heartbeats=recheck --official-heartbeats-report "$ROOT/rep_unk_recheck.json"
python3 -I - "$ROOT/rep_unk_recheck.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
assert rep["summary"]["unknown"] == 0, rep["summary"]
b = [m for m in rep["modules"] if m["module"] == "HbApp.B"][0]
assert b["status"] == "official_passed" and b["verification"] == "official", b
print("STEP6B-UNKNOWN-RECHECK-OK")
PY

rm -f .lake/paperlean-heartbeats.paperlean/HbApp.B-*.json .lake/paperlean-heartbeats.paperlean/HbApp.B-*.verdict.json
run lake paperlean build --official-heartbeats=rebuild --official-heartbeats-report "$ROOT/rep_unk_rebuild.json"
python3 -I - "$ROOT/rep_unk_rebuild.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
rep = json.load(open(sys.argv[1]))
assert rep["summary"]["unknown"] == 0, rep["summary"]
b = [m for m in rep["modules"] if m["module"] == "HbApp.B"][0]
assert b["status"] == "below_threshold" and b["verification"] == "estimated", b
print("STEP6B-UNKNOWN-REBUILD-OK")
PY

# 7. Heartbeat publication safety (Issue 5):
#    7a. Pre-existing colliding attempt-0 temporary name (`<out>.tmp.<host>-<pid>-1`):
#        `exec lean` preserves PID so we pre-create the exact attempt-0 temp name before `exec`.
#        `O_EXCL` MUST NOT overwrite/unlink it; collision retry MUST succeed and publish `$HB_COLLIDE`.
mkdir -p "$ROOT/pubtest"
cat > "$ROOT/pubtest/PubTest.lean" <<'END'
def pubVal : Nat := 123
END
HB_COLLIDE="$ROOT/pubtest/PubTest-deadbeef.json"
COLLIDE_SENTINEL="do-not-overwrite-sentinel"
HOST_TAG="$(python3 -I -c 'import re, socket; s = socket.gethostname() or "host"; print(re.sub(r"[^A-Za-z0-9._-]", "_", s))')"
sh -c '
  tmp="$1.tmp.$2-$$-1"
  printf "%s" "$3" > "$tmp"
  printf "%s" "$tmp" > "$4"
  export PAPERLEAN_HEARTBEATS_FILE="$1"
  export PAPERLEAN_HEARTBEATS_KEY="deadbeef"
  exec lean -R "$7" -o "$5" "$6"
' _ "$HB_COLLIDE" "$HOST_TAG" "$COLLIDE_SENTINEL" "$ROOT/pubtest/pre_tmp_path.txt" "$ROOT/pubtest/PubTest.olean" "$ROOT/pubtest/PubTest.lean" "$ROOT/pubtest"
PRE_TMP="$(cat "$ROOT/pubtest/pre_tmp_path.txt")"
[ -f "$HB_COLLIDE" ] || fail "collision-retry heartbeat record was not published"
[ -f "$PRE_TMP" ] || fail "pre-existing colliding temp file was deleted ($PRE_TMP)"
[ "$(cat "$PRE_TMP")" = "$COLLIDE_SENTINEL" ] || fail "pre-existing colliding temp file was overwritten!"
python3 -I - "$HB_COLLIDE" "$ROOT/pubtest" "$PRE_TMP" <<'PY'
import json, pathlib, sys
d = json.load(open(sys.argv[1]))
assert d["traceHash"] == "deadbeef" and len(d["decls"]) >= 1, d
pubdir = pathlib.Path(sys.argv[2])
pre = pathlib.Path(sys.argv[3]).name
tmps = [p.name for p in pubdir.glob("*.tmp.*")]
assert tmps == [pre], f"unexpected leftover temp files: {tmps} (expected only {pre})"
print("STEP7A-TEMP-COLLISION-RETRY-OK")
PY

#    7b. Unwritable/unpublishable destination:
#        (i) Direct `lean` fails (non-zero exit), prints heartbeat publication error, writes NO `.olean`,
#            and leaves NO `.tmp.*` file — tested via rename-to-directory (`EISDIR`, works for all uids)
#            and via `chmod 0555` (`EACCES`) whenever not running as uid 0.
mkdir -p "$ROOT/pub_fail_dir/target_is_dir.json/nested"
rm -f "$ROOT/pubtest/PubTest_fail.olean"
set +e
PAPERLEAN_HEARTBEATS_FILE="$ROOT/pub_fail_dir/target_is_dir.json" \
PAPERLEAN_HEARTBEATS_KEY="deadbeef" \
  lean -R "$ROOT/pubtest" -o "$ROOT/pubtest/PubTest_fail.olean" "$ROOT/pubtest/PubTest.lean" \
  >"$ROOT/ro_lean.out" 2>"$ROOT/ro_lean.err"
rc=$?
set -e
[ "$rc" -ne 0 ] || fail "lean succeeded despite unpublishable PAPERLEAN_HEARTBEATS_FILE (EISDIR)!"
[ ! -f "$ROOT/pubtest/PubTest_fail.olean" ] || fail "lean wrote .olean despite heartbeat publication failure!"
if ls "$ROOT/pub_fail_dir"/*.tmp.* >/dev/null 2>&1; then
  fail "leftover .tmp.* file after failed heartbeat publication!"
fi
grep -qi "heartbeat" "$ROOT/ro_lean.err" "$ROOT/ro_lean.out" || fail "missing heartbeat publication error: $(cat "$ROOT/ro_lean.err") $(cat "$ROOT/ro_lean.out")"

if [ "$(id -u)" -ne 0 ]; then
  mkdir -p "$ROOT/ro_hb_dir"
  chmod 0555 "$ROOT/ro_hb_dir"
  rm -f "$ROOT/pubtest/PubTest_ro.olean"
  set +e
  PAPERLEAN_HEARTBEATS_FILE="$ROOT/ro_hb_dir/PubTest-deadbeef.json" \
  PAPERLEAN_HEARTBEATS_KEY="deadbeef" \
    lean -R "$ROOT/pubtest" -o "$ROOT/pubtest/PubTest_ro.olean" "$ROOT/pubtest/PubTest.lean" \
    >"$ROOT/ro_eacces.out" 2>"$ROOT/ro_eacces.err"
  rc=$?
  set -e
  chmod 0755 "$ROOT/ro_hb_dir"
  [ "$rc" -ne 0 ] || fail "lean succeeded despite unwritable chmod 0555 PAPERLEAN_HEARTBEATS_FILE!"
  [ ! -f "$ROOT/pubtest/PubTest_ro.olean" ] || fail "lean wrote .olean despite EACCES heartbeat failure!"
fi

#        (ii) `paperlean build --official-heartbeats` when heartbeat publication fails MUST fail the build
#             rather than accepting a missing or older same-key record!
C_HASH="$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["depHash"])' .lake/build/lib/lean/HbApp/C.trace)"
C_REC=".lake/paperlean-heartbeats.paperlean/HbApp.C-${C_HASH}.json"
[ -f "$C_REC" ] || fail "expected existing same-key record $C_REC"
rm -f .lake/build/lib/lean/HbApp/C.trace .lake/build/lib/lean/HbApp/C.olean
if [ "$(id -u)" -ne 0 ]; then
  chmod 0555 .lake/paperlean-heartbeats.paperlean
else
  # Under uid 0 (e.g. user namespace), replace the target record path with a non-empty directory so
  # rename(tmp, target) fails with EISDIR/ENOTEMPTY deterministically.
  mv "$C_REC" "$ROOT/c_rec.bak"
  mkdir -p "$C_REC/blocker"
fi
set +e
lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/rep_ro.json" HbApp.C \
  >"$ROOT/ro_build.out" 2>"$ROOT/ro_build.err"
rc=$?
set -e
if [ "$(id -u)" -ne 0 ]; then
  chmod 0755 .lake/paperlean-heartbeats.paperlean
else
  rm -rf "$C_REC"
  mv "$ROOT/c_rec.bak" "$C_REC"
fi
[ "$rc" -ne 0 ] || fail "paperlean build succeeded despite heartbeat publication failure!"
[ ! -f ".lake/build/lib/lean/HbApp/C.trace" ] || fail "C.trace written despite heartbeat publication failure!"
[ ! -f ".lake/build/lib/lean/HbApp/C.olean" ] || fail "C.olean written despite heartbeat publication failure!"
echo "STEP7B-UNWRITABLE-PUBLICATION-FAILED-OK"

# 8. `paperlean clean` removes heartbeat records.
run lake paperlean clean
[ ! -d ".lake/paperlean-heartbeats.paperlean" ] || fail "paperlean clean did not remove .lake/paperlean-heartbeats.paperlean"

# 9. H1 regression: editing an untargeted built source file MUST invalidate its cached official
#    verdict; warm and cold `--official-heartbeats=exact` must both exit 1 with the current type error.
H1_WS="$ROOT/h1_pair"
mkdir -p "$H1_WS"
cat > "$H1_WS/lakefile.toml" <<'END'
name = "Pair"
defaultTargets = ["One", "Two"]
[[lean_lib]]
name = "One"
[[lean_lib]]
name = "Two"
END
printf 'def one : Nat := 1\n' > "$H1_WS/One.lean"
printf 'def two : Nat := 2\n' > "$H1_WS/Two.lean"
(cd "$H1_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1_init.json")
python3 -I - "$ROOT/h1_init.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
d = json.load(open(sys.argv[1]))
assert d["summary"]["officialPassed"] == 2 and d["summary"]["officialFailed"] == 0, d["summary"]
PY
# Edit ONLY Two.lean to a type error, then run targeted build of One with --official-heartbeats=exact (warm cache!)
printf 'def two : Nat := "not a Nat"\n' > "$H1_WS/Two.lean"
set +e
(cd "$H1_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build One --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1_warm.json" \
  >"$ROOT/h1_warm.out" 2>"$ROOT/h1_warm.err")
rc_warm=$?
set -e
[ "$rc_warm" -ne 0 ] || fail "H1 regression: warm exact check returned 0 after Two.lean was edited to a type error!"
rm -f "$H1_WS"/.lake/paperlean-heartbeats.paperlean/Two-*.verdict.json
set +e
(cd "$H1_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build One --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1_cold.json" \
  >"$ROOT/h1_cold.out" 2>"$ROOT/h1_cold.err")
rc_cold=$?
set -e
[ "$rc_cold" -ne 0 ] || fail "H1 control: cold exact check unexpectedly returned 0!"
python3 -I - "$ROOT/h1_warm.json" "$ROOT/h1_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
w, c = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
tw = [m for m in w["modules"] if m["module"] == "Two"][0]
tc = [m for m in c["modules"] if m["module"] == "Two"][0]
assert tw["status"] == "official_failed" and tw["cached"] is False, tw
assert tc["status"] == "official_failed" and tc["cached"] is False, tc
assert any("type mismatch" in d["data"].lower() for d in tw["officialDiagnostics"]), tw
print("STEP9-H1-SOURCE-BINDING-OK")
PY

# 9b. H1 dependency regression: an import preceded by an inline block comment (`/- documentation -/ import Dep`)
#     must be resolved via Lean's actual header parser and hashed into `Use`'s verdict cache key.
#     Changing `Dep.dep` from `Nat` to `String` and rebuilding only `Dep` must invalidate `Use`'s
#     warm cached pass so both warm and cold exact checks exit 1 with the exact same diagnostic.
H1D_WS="$ROOT/h1_dep_comment"
mkdir -p "$H1D_WS"
cat > "$H1D_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use", "Dep"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
[[lean_lib]]
name = "Dep"
END
printf 'def first := 0\n' > "$H1D_WS/First.lean"
printf 'def useDep : Nat := 0\n' > "$H1D_WS/Use.lean"
printf 'def dep : Nat := 4\n' > "$H1D_WS/Dep.lean"
(cd "$H1D_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1d_init.json")
printf '/- documentation -/ import Dep\ndef useDep : Nat := dep\n' > "$H1D_WS/Use.lean"
(cd "$H1D_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1d_obs.json")
printf 'def dep : String := "x"\n' > "$H1D_WS/Dep.lean"
set +e
(cd "$H1D_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build Dep --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1d_warm.json" \
  >"$ROOT/h1d_warm.out" 2>"$ROOT/h1d_warm.err")
rc_h1d_warm=$?
set -e
[ "$rc_h1d_warm" -eq 1 ] || fail "H1 dep regression: warm exact check returned $rc_h1d_warm (expected 1)!"
rm -f "$H1D_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
set +e
(cd "$H1D_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1d_cold.json" \
  >"$ROOT/h1d_cold.out" 2>"$ROOT/h1d_cold.err")
rc_h1d_cold=$?
set -e
[ "$rc_h1d_cold" -eq 1 ] || fail "H1 dep control: cold exact check returned $rc_h1d_cold (expected 1)!"
python3 -I - "$ROOT/h1d_warm.json" "$ROOT/h1d_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
w, c = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
uw = [m for m in w["modules"] if m["module"] == "Use"][0]
uc = [m for m in c["modules"] if m["module"] == "Use"][0]
assert uw["status"] == "official_failed" and uw["cached"] is False, uw
assert uc["status"] == "official_failed" and uc["cached"] is False, uc
assert uw["officialDiagnostics"] == uc["officialDiagnostics"], (uw["officialDiagnostics"], uc["officialDiagnostics"])
assert any("type mismatch" in d["data"].lower() for d in uw["officialDiagnostics"]), uw
print("STEP9B-H1-COMMENT-IMPORT-DEP-OK")
PY

# 9c. External elaboration input (`include_str`) regression:
#     Unchanged `fixture.txt` MUST still hit the cached verdict (`cached: true`).
#     Changing only `fixture.txt` MUST invalidate `Use`'s cached pass so both warm and cold exact
#     checks exit 1 with the exact same official diagnostic, while `First` remains cached.
H1I_WS="$ROOT/h1_include_str"
mkdir -p "$H1I_WS"
cat > "$H1I_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
END
printf 'def first := 0\n' > "$H1I_WS/First.lean"
printf 'def useInput := 0\n' > "$H1I_WS/Use.lean"
(cd "$H1I_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build Use --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1i_init.json")
printf 'ok' > "$H1I_WS/fixture.txt"
printf 'def useInput : String := include_str "fixture.txt"\nexample : useInput = "ok" := rfl\n' > "$H1I_WS/Use.lean"
(cd "$H1I_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1i_obs.json")
# Unchanged cacheable input must hit:
(cd "$H1I_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1i_hit.json")
python3 -I - "$ROOT/h1i_hit.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
d = json.load(open(sys.argv[1]))
by = {m["module"]: m for m in d["modules"]}
assert by["First"]["status"] == "official_passed" and by["First"]["cached"] is _EXP_CACHED, by["First"]
assert by["Use"]["status"] == "official_passed" and by["Use"]["cached"] is _EXP_CACHED, by["Use"]
print("STEP9C-INCLUDE-STR-UNCHANGED-HIT-OK")
PY
# Mutate only fixture.txt -> warm & cold must both exit 1 with identical official diagnostic:
printf 'changed' > "$H1I_WS/fixture.txt"
(cd "$H1I_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1i_warm.json")
rm -f "$H1I_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
(cd "$H1I_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1i_cold.json")
python3 -I - "$ROOT/h1i_warm.json" "$ROOT/h1i_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
w, c = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
byw = {m["module"]: m for m in w["modules"]}
byc = {m["module"]: m for m in c["modules"]}
assert byw["First"]["status"] == "official_passed", byw["First"]
assert byc["First"]["status"] == "official_passed" and byc["First"]["cached"] is _EXP_CACHED, byc["First"]
assert byw["Use"]["status"] == "official_failed" and byw["Use"]["cached"] is False, byw["Use"]
assert byc["Use"]["status"] == "official_failed" and byc["Use"]["cached"] is False, byc["Use"]
assert byw["Use"]["officialDiagnostics"] == byc["Use"]["officialDiagnostics"], (byw["Use"]["officialDiagnostics"], byc["Use"]["officialDiagnostics"])
assert any("type mismatch" in d["data"].lower() for d in byw["Use"]["officialDiagnostics"]), byw["Use"]
print("STEP9C-INCLUDE-STR-CHANGED-REJECTED-OK")
PY

# 9d. Transitive official-sysroot import regression:
#     Removing a transitive sysroot `.olean` (`ReviewLeaf.olean` imported by `ReviewParent.olean`
#     in the official prefix) MUST invalidate `Use`'s cached pass so both warm and cold exact checks
#     exit 1 with identical `unknown module prefix 'ReviewLeaf'` diagnostics, while unchanged inputs hit.
SYS_ROOT="$ROOT/h1_sysroot_test"
SYS_OFF="$SYS_ROOT/official"
SYS_EXT="$SYS_ROOT/extras"
SYS_WS="$SYS_ROOT/ws"
mkdir -p "$SYS_OFF/bin" "$SYS_OFF/lib/lean" "$SYS_EXT" "$SYS_WS"
ORIG_OFF_PFX="$("$OFFICIAL_LEAN" --print-prefix)"
cp "$OFFICIAL_LEAN" "$SYS_OFF/bin/lean"
for f in "$ORIG_OFF_PFX"/lib/*; do
  [ "${f##*/}" = lean ] || ln -s "$f" "$SYS_OFF/lib/"
done
ln -s "$ORIG_OFF_PFX"/lib/lean/* "$SYS_OFF/lib/lean/"
printf 'def reviewLeaf : Nat := 5\n' > "$SYS_EXT/ReviewLeaf.lean"
printf 'import ReviewLeaf\ndef reviewParent := reviewLeaf\n' > "$SYS_EXT/ReviewParent.lean"
(cd "$SYS_EXT" && env LEAN_PATH="$SYS_EXT" "$OFFICIAL_LEAN" -o ReviewLeaf.olean ReviewLeaf.lean)
(cd "$SYS_EXT" && env LEAN_PATH="$SYS_EXT" "$OFFICIAL_LEAN" -o ReviewParent.olean ReviewParent.lean)
cp "$SYS_EXT/ReviewLeaf.olean" "$SYS_EXT/ReviewParent.olean" "$SYS_OFF/lib/lean/"
cat > "$SYS_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
END
printf 'def first := 0\n' > "$SYS_WS/First.lean"
printf 'def useInput := 0\n' > "$SYS_WS/Use.lean"
(cd "$SYS_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$SYS_OFF/bin/lean" \
  lake paperlean build Use --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1s_init.json")
printf 'import ReviewParent\ndef useInput : Nat := reviewParent\n' > "$SYS_WS/Use.lean"
(cd "$SYS_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$SYS_OFF/bin/lean" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1s_obs.json")
# Unchanged sysroot transitive import must hit:
(cd "$SYS_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$SYS_OFF/bin/lean" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1s_hit.json")
python3 -I - "$ROOT/h1s_hit.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
d = json.load(open(sys.argv[1]))
by = {m["module"]: m for m in d["modules"]}
assert by["First"]["status"] == "official_passed" and by["First"]["cached"] is _EXP_CACHED, by["First"]
assert by["Use"]["status"] == "official_passed" and by["Use"]["cached"] is _EXP_CACHED, by["Use"]
print("STEP9D-SYSROOT-UNCHANGED-HIT-OK")
PY
# Remove transitive sysroot dependency ReviewLeaf.olean -> warm & cold must both exit 1 identically:
mv "$SYS_OFF/lib/lean/ReviewLeaf.olean" "$SYS_EXT/removed.olean"
(cd "$SYS_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$SYS_OFF/bin/lean" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1s_warm.json")
rm -f "$SYS_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
(cd "$SYS_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$SYS_OFF/bin/lean" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1s_cold.json")
python3 -I - "$ROOT/h1s_warm.json" "$ROOT/h1s_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
w, c = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
byw = {m["module"]: m for m in w["modules"]}
byc = {m["module"]: m for m in c["modules"]}
assert byw["First"]["status"] == "official_passed", byw["First"]
assert byc["First"]["status"] == "official_passed" and byc["First"]["cached"] is _EXP_CACHED, byc["First"]
assert byw["Use"]["status"] == "official_failed" and byw["Use"]["cached"] is False, byw["Use"]
assert byc["Use"]["status"] == "official_failed" and byc["Use"]["cached"] is False, byc["Use"]
assert byw["Use"]["officialDiagnostics"] == byc["Use"]["officialDiagnostics"], (byw["Use"]["officialDiagnostics"], byc["Use"]["officialDiagnostics"])
assert any("unknown module prefix 'ReviewLeaf'" in d["data"] for d in byw["Use"]["officialDiagnostics"]), byw["Use"]
print("STEP9D-SYSROOT-TRANSITIVE-REMOVED-OK")
PY

# 9e. File metadata regression (`System.FilePath.metadata` / `mtime`):
#     Unchanged metadata hits cache; changing ONLY `mtime` (same bytes) MUST invalidate `Use`
#     so warm and cold exact checks both exit 1 with identical diagnostic while `First` stays cached.
H1M_WS="$ROOT/h1_metadata"
mkdir -p "$H1M_WS"
cat > "$H1M_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
END
printf 'def first := 0\n' > "$H1M_WS/First.lean"
printf 'def useInput := 0\n' > "$H1M_WS/Use.lean"
(cd "$H1M_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build Use --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1m_init.json")
printf 'same bytes\n' > "$H1M_WS/fixture.txt"
touch -m -d @1500000000 "$H1M_WS/fixture.txt"
cat > "$H1M_WS/Use.lean" <<'END'
#eval show IO Unit from do
  let info ← ("fixture.txt" : System.FilePath).metadata
  unless info.modified.sec == 1500000000 do
    throw (IO.userError "unexpected fixture modification time")
END
(cd "$H1M_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1m_obs.json")
(cd "$H1M_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1m_hit.json")
python3 -I - "$ROOT/h1m_hit.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
by = {m["module"]: m for m in json.load(open(sys.argv[1]))["modules"]}
assert by["First"]["status"] == "official_passed" and by["First"]["cached"] is _EXP_CACHED, by["First"]
assert by["Use"]["status"] == "official_passed" and by["Use"]["cached"] is _EXP_CACHED, by["Use"]
print("STEP9E-METADATA-UNCHANGED-HIT-OK")
PY
touch -m -d @1600000000 "$H1M_WS/fixture.txt"
(cd "$H1M_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1m_warm.json")
rm -f "$H1M_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
(cd "$H1M_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1m_cold.json")
python3 -I - "$ROOT/h1m_warm.json" "$ROOT/h1m_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
byw = {m["module"]: m for m in json.load(open(sys.argv[1]))["modules"]}
byc = {m["module"]: m for m in json.load(open(sys.argv[2]))["modules"]}
assert byw["First"]["status"] == "official_passed", byw["First"]
assert byc["First"]["status"] == "official_passed" and byc["First"]["cached"] is _EXP_CACHED, byc["First"]
assert byw["Use"]["status"] == "official_failed" and byw["Use"]["cached"] is False, byw["Use"]
assert byc["Use"]["status"] == "official_failed" and byc["Use"]["cached"] is False, byc["Use"]
assert byw["Use"]["officialDiagnostics"] == byc["Use"]["officialDiagnostics"], (byw["Use"], byc["Use"])
assert any("unexpected fixture modification time" in d["data"] for d in byw["Use"]["officialDiagnostics"]), byw["Use"]
print("STEP9E-METADATA-CHANGED-REJECTED-OK")
PY

# 9f. Inherited environment variable regression (`IO.getEnv`):
#     Verdict must be bound to the effective child environment digest WITHOUT persisting raw values.
#     Unchanged env hits cache; changing an inherited variable MUST invalidate and reject identically.
H1E_WS="$ROOT/h1_env"
mkdir -p "$H1E_WS"
cat > "$H1E_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
END
printf 'def first := 0\n' > "$H1E_WS/First.lean"
printf 'def useInput := 0\n' > "$H1E_WS/Use.lean"
(cd "$H1E_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" PL_REVIEW_FIXTURE_STATE=allow_secret_tok \
  lake paperlean build Use --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1e_init.json")
cat > "$H1E_WS/Use.lean" <<'END'
#eval show IO Unit from do
  if (← IO.getEnv "PL_REVIEW_FIXTURE_STATE") == some "deny" then
    throw (IO.userError "unexpected fixture environment value")
END
(cd "$H1E_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" PL_REVIEW_FIXTURE_STATE=allow_secret_tok \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1e_obs.json")
# Raw env var name and secret value must NOT be persisted in any cached verdict file:
if [ "$HB_CAN_CACHE" = "1" ] && grep -rq 'allow_secret_tok\|PL_REVIEW_FIXTURE_STATE' "$H1E_WS/.lake/paperlean-heartbeats.paperlean/"*.verdict.json; then
  fail "raw environment variable name or value persisted in verdict cache!"
fi
# Unchanged env must hit cache:
(cd "$H1E_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" PL_REVIEW_FIXTURE_STATE=allow_secret_tok \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1e_hit.json")
python3 -I - "$ROOT/h1e_hit.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
by = {m["module"]: m for m in json.load(open(sys.argv[1]))["modules"]}
assert by["First"]["status"] == "official_passed" and by["First"]["cached"] is _EXP_CACHED, by["First"]
assert by["Use"]["status"] == "official_passed" and by["Use"]["cached"] is _EXP_CACHED, by["Use"]
print("STEP9F-ENV-UNCHANGED-HIT-AND-NO-RAW-LEAK-OK")
PY
(cd "$H1E_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" PL_REVIEW_FIXTURE_STATE=deny \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1e_warm.json")
rm -f "$H1E_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
(cd "$H1E_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" PL_REVIEW_FIXTURE_STATE=deny \
  lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1e_cold.json")
python3 -I - "$ROOT/h1e_warm.json" "$ROOT/h1e_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
byw = {m["module"]: m for m in json.load(open(sys.argv[1]))["modules"]}
byc = {m["module"]: m for m in json.load(open(sys.argv[2]))["modules"]}
assert byw["Use"]["status"] == "official_failed" and byw["Use"]["cached"] is False, byw["Use"]
assert byc["Use"]["status"] == "official_failed" and byc["Use"]["cached"] is False, byc["Use"]
assert byw["Use"]["officialDiagnostics"] == byc["Use"]["officialDiagnostics"], (byw["Use"], byc["Use"])
assert any("unexpected fixture environment value" in d["data"] for d in byw["Use"]["officialDiagnostics"]), byw["Use"]
print("STEP9F-ENV-CHANGED-REJECTED-OK")
PY

# 9g. Concurrent mid-check modification (read-version binding) regression:
#     Overwriting `fixture.txt` right after official Lean closes it (while Lean still runs) MUST
#     prevent publishing a verdict bound to the new bytes; warm and cold checks must both reject.
if [ "$(uname -s)" = Linux ]; then
  H1R_WS="$ROOT/h1_read_version"
  mkdir -p "$H1R_WS"
  cat > "$H1R_WS/lakefile.toml" <<'END'
name = "pair"
defaultTargets = ["First", "Use"]
[[lean_lib]]
name = "First"
[[lean_lib]]
name = "Use"
END
  printf 'def first := 0\n' > "$H1R_WS/First.lean"
  printf 'def useInput := 0\n' > "$H1R_WS/Use.lean"
  (cd "$H1R_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
    lake paperlean build Use --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1r_init.json")
  printf 'first version' > "$H1R_WS/fixture.txt"
  cat > "$H1R_WS/Use.lean" <<'END'
#eval show IO Unit from do
  let value ← IO.FS.readFile "fixture.txt"
  IO.sleep 1500
  unless value == "first version" do
    throw (IO.userError "fixture version changed")
END
  rm -f "$ROOT/h1r_armed"
  (
    cd "$H1R_WS"
    python3 -I -u - "$ROOT/h1r_armed" <<'PY' &
import ctypes, os, signal, sys
signal.alarm(100)
libc = ctypes.CDLL(None, use_errno=True)
fd = libc.inotify_init1(0)
assert fd >= 0 and libc.inotify_add_watch(fd, b"fixture.txt", 16) >= 0
open(sys.argv[1], "x").close()
os.read(fd, 4096)
with open("fixture.txt", "w") as fixture:
    fixture.write("second version")
PY
    watcher=$!
    for _ in $(seq 1 50); do [ -f "$ROOT/h1r_armed" ] && break; sleep 0.1; done
    [ -f "$ROOT/h1r_armed" ] || fail "h1r inotify watcher failed to arm"
    run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
      lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1r_obs.json"
    wait "$watcher"
  )
  (cd "$H1R_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
    lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1r_warm.json")
  rm -f "$H1R_WS"/.lake/paperlean-heartbeats.paperlean/Use-*.verdict.json
  (cd "$H1R_WS" && run_exit 1 env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
    lake paperlean build First --official-heartbeats=exact --official-heartbeats-report "$ROOT/h1r_cold.json")
  python3 -I - "$ROOT/h1r_warm.json" "$ROOT/h1r_cold.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
byw = {m["module"]: m for m in json.load(open(sys.argv[1]))["modules"]}
byc = {m["module"]: m for m in json.load(open(sys.argv[2]))["modules"]}
assert byw["First"]["status"] == "official_passed", byw["First"]
assert byc["First"]["status"] == "official_passed" and byc["First"]["cached"] is _EXP_CACHED, byc["First"]
assert byw["Use"]["status"] == "official_failed" and byw["Use"]["cached"] is False, byw["Use"]
assert byc["Use"]["status"] == "official_failed" and byc["Use"]["cached"] is False, byc["Use"]
assert byw["Use"]["officialDiagnostics"] == byc["Use"]["officialDiagnostics"], (byw["Use"], byc["Use"])
assert any("fixture version changed" in d["data"] for d in byw["Use"]["officialDiagnostics"]), byw["Use"]
print("STEP9G-CONCURRENT-READ-VERSION-REJECTED-OK")
PY
fi

# 10. L1 regression: plain `lake build` with autoImplicit=false leaves Sw.setup.json; switching to
#     autoImplicit=true and running accelerated `--official-heartbeats=exact` MUST use current
#     effective options (pass warm & cold), and flipping back to false MUST fail warm & cold.
L1_WS="$ROOT/l1_switch"
mkdir -p "$L1_WS"
cat > "$L1_WS/lakefile.toml" <<'END'
name = "switchtest"
defaultTargets = ["Sw"]
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "Sw"
[[lean_lib]]
name = "Other"
END
printf 'def witness (value : Nat) := value\n' > "$L1_WS/Sw.lean"
printf 'def otherVal : Nat := 1\n' > "$L1_WS/Other.lean"
(cd "$L1_WS" && run lake build)
[ -f "$L1_WS/.lake/build/ir/Sw.setup.json" ] || fail "L1 setup: expected Sw.setup.json from plain lake build"
cat > "$L1_WS/lakefile.toml" <<'END'
name = "switchtest"
defaultTargets = ["Sw"]
[leanOptions]
autoImplicit = true
[[lean_lib]]
name = "Sw"
[[lean_lib]]
name = "Other"
END
printf 'def witness (value : α) := value\n' > "$L1_WS/Sw.lean"
(cd "$L1_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/l1_true_cold.json")
(cd "$L1_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats=exact --official-heartbeats-report "$ROOT/l1_true_warm.json")
python3 -I - "$ROOT/l1_true_cold.json" "$ROOT/l1_true_warm.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
c, w = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
sc = [m for m in c["modules"] if m["module"] == "Sw"][0]
sw = [m for m in w["modules"] if m["module"] == "Sw"][0]
assert sc["status"] == "official_passed" and sc["cached"] is False, sc
assert sw["status"] == "official_passed" and sw["cached"] is _EXP_CACHED, sw
print("STEP10A-L1-AUTOIMPLICIT-TRUE-OK")
PY
# Flip autoImplicit back to false and target ONLY Other (so Sw's .olean/.trace are untouched!):
# warm exact check MUST invalidate Sw's cached pass and fail on `Unknown identifier α`.
cat > "$L1_WS/lakefile.toml" <<'END'
name = "switchtest"
defaultTargets = ["Sw"]
[leanOptions]
autoImplicit = false
[[lean_lib]]
name = "Sw"
[[lean_lib]]
name = "Other"
END
set +e
(cd "$L1_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build Other --official-heartbeats=exact --official-heartbeats-report "$ROOT/l1_false_warm.json" \
  >"$ROOT/l1_false.out" 2>"$ROOT/l1_false.err")
rc_l1_false=$?
set -e
[ "$rc_l1_false" -ne 0 ] || fail "L1 regression: flipping autoImplicit back to false still passed warm exact check!"
python3 -I - "$ROOT/l1_false_warm.json" <<'PY'
import json, os, sys
_EXP_CACHED = (os.environ.get("HB_CAN_CACHE") == "1")
d = json.load(open(sys.argv[1]))
sw = [m for m in d["modules"] if m["module"] == "Sw"][0]
assert sw["status"] == "official_failed" and sw["cached"] is False, sw
print("STEP10B-L1-AUTOIMPLICIT-FALSE-OK")
PY

# 11. C1 regression: `--official-heartbeats-report` requires a non-flag path and `--official-heartbeats`.
C1_WS="$ROOT/c1_cli"
mkdir -p "$C1_WS"
cat > "$C1_WS/lakefile.toml" <<'END'
name = "c1test"
defaultTargets = ["C1Mod"]
[[lean_lib]]
name = "C1Mod"
END
printf 'def c1Val : Nat := 1\n' > "$C1_WS/C1Mod.lean"
for bad_case in "swallowed" "standalone" "empty_eq" "flag_eq"; do
  set +e
  case "$bad_case" in
    swallowed)
      (cd "$C1_WS" && lake paperlean build --official-heartbeats-report --official-heartbeats >"$ROOT/c1_$bad_case.out" 2>"$ROOT/c1_$bad_case.err")
      ;;
    standalone)
      (cd "$C1_WS" && lake paperlean build --official-heartbeats-report "$ROOT/c1_should_not_exist.json" >"$ROOT/c1_$bad_case.out" 2>"$ROOT/c1_$bad_case.err")
      ;;
    empty_eq)
      (cd "$C1_WS" && lake paperlean build --official-heartbeats --official-heartbeats-report= >"$ROOT/c1_$bad_case.out" 2>"$ROOT/c1_$bad_case.err")
      ;;
    flag_eq)
      (cd "$C1_WS" && lake paperlean build --official-heartbeats --official-heartbeats-report=-foo >"$ROOT/c1_$bad_case.out" 2>"$ROOT/c1_$bad_case.err")
      ;;
  esac
  rc=$?
  set -e
  [ "$rc" -ne 0 ] || fail "C1 ($bad_case): expected non-zero exit"
  [ ! -f "$C1_WS/.lake/build/lib/lean/C1Mod.olean" ] || fail "C1 ($bad_case): built module despite invalid CLI flags!"
  [ ! -e "$C1_WS/--official-heartbeats" ] || fail "C1 ($bad_case): created file named --official-heartbeats!"
  [ ! -e "$ROOT/c1_should_not_exist.json" ] || fail "C1 ($bad_case): created report without --official-heartbeats!"
done
# Valid `--official-heartbeats-report=PATH` before `--official-heartbeats` works:
(cd "$C1_WS" && run env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats-report="$ROOT/c1_ok.json" --official-heartbeats)
[ -f "$ROOT/c1_ok.json" ] || fail "C1: valid --official-heartbeats-report=PATH did not write report"
echo "STEP11-C1-REPORT-ARG-VALIDATION-OK"

# 12. H2 regression: when `.lake/paperlean-heartbeats.paperlean` is blocked by a regular file,
#     default `paperlean build` (without `--official-heartbeats`) warns and succeeds, whereas
#     `paperlean build --official-heartbeats` still fails cleanly.
H2_WS="$ROOT/h2_blocked"
mkdir -p "$H2_WS/.lake"
cat > "$H2_WS/lakefile.toml" <<'END'
name = "h2test"
defaultTargets = ["H2Mod"]
[[lean_lib]]
name = "H2Mod"
END
printf 'def h2Val : Nat := 42\n' > "$H2_WS/H2Mod.lean"
printf 'not a directory\n' > "$H2_WS/.lake/paperlean-heartbeats.paperlean"
(cd "$H2_WS" && run lake paperlean build)
[ -f "$H2_WS/.lake/build/lib/lean/H2Mod.olean" ] || fail "H2: default paperlean build failed to produce H2Mod.olean when heartbeat dir was blocked"
# Now force rebuild with explicit `--official-heartbeats` -> MUST fail!
rm -f "$H2_WS/.lake/build/lib/lean/H2Mod.olean" "$H2_WS/.lake/build/lib/lean/H2Mod.trace"
set +e
(cd "$H2_WS" && env PAPERLEAN_OFFICIAL_LEAN="$OFFICIAL_LEAN" \
  lake paperlean build --official-heartbeats --official-heartbeats-report "$ROOT/h2_fail.json" \
  >"$ROOT/h2_fail.out" 2>"$ROOT/h2_fail.err")
rc_h2=$?
set -e
[ "$rc_h2" -ne 0 ] || fail "H2: explicit --official-heartbeats unexpectedly succeeded with blocked heartbeat dir"
[ ! -f "$H2_WS/.lake/build/lib/lean/H2Mod.olean" ] || fail "H2: explicit --official-heartbeats wrote .olean despite heartbeat failure"
echo "STEP12-H2-OPTIONAL-DEFAULT-REQUIRED-EXPLICIT-OK"
