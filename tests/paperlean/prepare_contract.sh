# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Verifies the `paperlean prepare` contract:
# 1. A failed requested import image makes `paperlean prepare` exit non-zero and leaves
#    an unprepared workspace with no `env.json` or half-written `image-*` / `bind/` files.
# 2. A failed prepare on a workspace with a previous valid generation preserves the
#    previous `env.json`, image, bindings, and packs completely usable.
# 3. A concurrent reader during a succeeding `paperlean prepare` publication sees either
#    the old valid generation or the new valid generation cleanly, never half-written data.
# 4. `paperlean prepare` succeeds when `.lake/packages` is read-only and never writes there.

case "$(uname -s)" in Linux|Darwin) ;; *) return 0 ;; esac

cd "$TMP_DIR"
unset PAPERLEAN_DATA LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
ROOT="$(pwd -P)"
export PAPERLEAN_CACHE_DIR="$ROOT/cache"

REAL_LEAN="$(command -v lean)"
[ -x "$REAL_LEAN" ] || fail "cannot find lean on PATH"
REAL_SYSROOT="$("$REAL_LEAN" --print-prefix)"
mkdir -p "$ROOT/fake_sysroot/bin"
ln -s "$REAL_SYSROOT/lib" "$ROOT/fake_sysroot/lib"
ln -s "$REAL_SYSROOT/include" "$ROOT/fake_sysroot/include"

# Wrapper inside a fake sysroot that fails only when `writeImage` runs `Image.lean` and FAIL_IMAGE=1.
cat > "$ROOT/fake_sysroot/bin/lean" <<END
#!/bin/sh
if [ "\${FAIL_IMAGE:-0}" = "1" ] && [ "\$1" = "--run" ]; then
  case "\$2" in
    */Image.lean)
      echo "simulated image write failure" >&2
      exit 1
      ;;
  esac
fi
exec "$REAL_LEAN" "\$@"
END
chmod +x "$ROOT/fake_sysroot/bin/lean"

# Build a minimal workspace with one dependency package.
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
@[expose] def depVal : Nat := 11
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
theorem appThm : depVal = 11 := rfl
end
END

cd "$ROOT/ws"

# 1. Failed image on an unprepared workspace: must exit non-zero and leave no prepared data.
set +e
LAKE_OVERRIDE_LEAN=1 LEAN_SYSROOT="$ROOT/fake_sysroot" FAIL_IMAGE=1 \
  lake paperlean prepare --no-native >"$ROOT/fail1.out" 2>"$ROOT/fail1.err"
rc1=$?
set -e
[ "$rc1" -ne 0 ] || fail "prepare exited 0 despite failed import image (empty workspace)"
[ ! -e ".lake/paperlean/env.json" ] || fail "env.json exists after failed initial prepare"
if ls -d .lake/paperlean/image-* >/dev/null 2>&1; then
  fail "leftover image-* dir after failed initial prepare"
fi
if [ -d ".lake/paperlean/bind" ] && [ -n "$(ls -A .lake/paperlean/bind)" ]; then
  fail "leftover bindings in bind/ after failed initial prepare"
fi
capture lake paperlean status
check_out_contains "none prepared: run \`paperlean prepare\`"

# 2. Valid prepare generation 1, then rebuild dep to v2, then fail image on prepare generation 2:
#    generation 1's env.json, image, and bindings must remain intact (no corruption, no leftover image-*).
run lake paperlean prepare --no-native
cp ".lake/paperlean/env.json" "$ROOT/gen1.env.json"
GEN1_IMG="$(ls -d .lake/paperlean/image-*)"
[ -n "$GEN1_IMG" ] || fail "expected gen1 image dir"
[ -f "$GEN1_IMG/image.paperlean" ] || fail "expected gen1 image.paperlean"

cat > "$ROOT/ws/.lake/packages/dep/Dep.lean" <<'END'
module
public section
@[expose] def depVal : Nat := 22
end
END
(cd "$ROOT/ws/.lake/packages/dep" && lake build Dep >/dev/null)

set +e
LAKE_OVERRIDE_LEAN=1 LEAN_SYSROOT="$ROOT/fake_sysroot" FAIL_IMAGE=1 \
  lake paperlean prepare --no-native >"$ROOT/fail2.out" 2>"$ROOT/fail2.err"
rc2=$?
set -e
[ "$rc2" -ne 0 ] || fail "prepare exited 0 despite failed import image (existing generation)"
cmp -s "$ROOT/gen1.env.json" ".lake/paperlean/env.json" || fail "failed prepare modified previous env.json"
[ -f "$GEN1_IMG/image.paperlean" ] || fail "failed prepare deleted previous generation image"
[ "$(ls -d .lake/paperlean/image-* | wc -l)" -eq 1 ] || fail "failed prepare left extra image-* dir"

# Readers using the preserved generation still build cleanly (falling back cleanly for changed dep).
cat > "$ROOT/ws/App.lean" <<'END'
module
public import Dep
public section
theorem appThm : depVal = 22 := rfl
end
END
run lake paperlean build

# 3. Concurrent reader during succeeding publication sees old or new generation cleanly.
cat > "$ROOT/ws/ReadProbe.lean" <<'END'
module
public import Dep
public section
theorem probeThm : depVal = 22 := rfl
end
END
READ_ERR="$ROOT/reader.err"
rm -f "$READ_ERR" "$ROOT/reader.stop"
(
  i=0
  while [ ! -f "$ROOT/reader.stop" ]; do
    i=$((i + 1))
    # Snapshot env.json if present and verify valid JSON + lean run with it succeeds.
    if [ -f "$ROOT/ws/.lake/paperlean/env.json" ]; then
      python3 -I -c 'import json,sys; json.load(open(sys.argv[1]))' "$ROOT/ws/.lake/paperlean/env.json" \
        || { echo "corrupt env.json at iter $i" >> "$READ_ERR"; break; }
    fi
    PAPERLEAN_ACCELERATE=1 lake env lean "$ROOT/ws/ReadProbe.lean" -o "$ROOT/probe_$i.olean" >/dev/null 2>&1 \
      || { echo "reader lean failed at iter $i" >> "$READ_ERR"; break; }
  done
) &
READER_PID=$!
for rep in 1 2 3; do
  lake paperlean prepare --no-native >/dev/null 2>&1 || true
done
touch "$ROOT/reader.stop"
wait "$READER_PID" || true
if [ -s "$READ_ERR" ]; then
  cat "$READ_ERR" >&2
  fail "concurrent reader observed invalid state during prepare publication"
fi
# Ensure clean final prepare succeeds.
run lake paperlean prepare --no-native

# 4. Read-only `.lake/packages`: prepare writes nothing inside `.lake/packages`.
find "$ROOT/ws/.lake/packages" -type f -exec chmod a-w {} +
find "$ROOT/ws/.lake/packages" -depth -type d -exec chmod a-w {} +
run env PAPERLEAN_CACHE_DIR="$ROOT/ro_cache" lake paperlean prepare --no-native
run lake paperlean build
find "$ROOT/ws/.lake/packages" -type d -exec chmod u+w {} +
find "$ROOT/ws/.lake/packages" -type f -exec chmod u+w {} +
