# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# In a workspace without dependencies, `paperlean status` and `paperlean build` say
# "no dependencies to prepare" after `paperlean prepare`, rather than "none prepared: run `paperlean prepare`".

cd "$TMP_DIR"
unset PAPERLEAN_DATA LEAN_OLEAN_PACK LEAN_IMPORT_IMAGE PAPERLEAN_NATIVE_LIBS
export PAPERLEAN_CACHE_DIR="$(pwd -P)/cache"
mkdir -p ws
cd ws
cat > lakefile.toml <<'END'
name = "solo"
defaultTargets = ["Solo"]
[[lean_lib]]
name = "Solo"
END
printf 'def solo : Nat := 1\n' > Solo.lean

# Before prepare: prompts to run prepare.
capture lake paperlean status
check_out_contains "none prepared: run \`paperlean prepare\`"

# Right after prepare: says "no dependencies to prepare".
run lake paperlean prepare
capture lake paperlean status
check_out_contains "no dependencies to prepare"
! grep -q "none prepared: run" "$CAPTURED.out.produced" || fail "status still prompted to prepare after prepare"

capture lake paperlean build
check_out_contains "PaperLean prepared data: no dependencies to prepare"
! grep -q "none prepared: run" "$CAPTURED.out.produced" || fail "build still prompted to prepare after prepare"

# After clean: back to "none prepared: run `paperlean prepare`".
run lake paperlean clean
capture lake paperlean status
check_out_contains "none prepared: run \`paperlean prepare\`"
