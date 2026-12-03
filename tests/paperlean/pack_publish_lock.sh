# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Pack publication is serialized by ONE lock that every writer of the pack's directory takes, whatever its filesystem,
# its environment or the spelling of the pack's path: the directory's file `.paperlean-publish.lock`, opened through the
# directory's descriptor (plus the directory itself where it can be locked, as earlier releases did). (2026-12-01: the
# lock file was `<parent><name>`, i.e. `..paperlean-publish.lock` for `pack.paperlean` but `./.paperlean-publish.lock`
# for `./pack.paperlean`; and a writer that could not lock the directory (NFS) locked the file while one that could
# locked the directory: other inodes, so their pack and identity renames could interleave.)
# Part 1: ordinary writers, both spellings, concurrently: every writer creates and takes the one lock file.
# Part 2: mixed writers: one cannot lock directories (an LD_PRELOAD `flock` that fails with EBADF on a directory, as
# NFS does), the other can; roles and spellings swap every round. After every round the pack must be usable with its
# recorded identity (`OLeanPack.verify`, `whyIgnored` both empty); the directory holds exactly the one lock file.

SRC="$TMP_DIR/src"
OUT="$TMP_DIR/out"
mkdir -p "$SRC/a" "$SRC/b" "$OUT"
for d in a b; do
  for i in 1 2 3; do
    printf 'def %s%s : Nat := %s\n' "$d" "$i" "$i" > "$SRC/$d/M$i.lean"
    (cd "$SRC/$d" && run lean -o "$SRC/$d/M$i.olean" "M$i.lean")
  done
done
cat > "$TMP_DIR/pack.lean" <<'EOF'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let n ← Lean.PaperLean.OLeanPack.create #[args[1]!] args[0]! (baseAddr := 0x200000000000)
  IO.println s!"packed {n}"
EOF
cat > "$TMP_DIR/verify.lean" <<'EOF'
import Lean.PaperLean.OLeanPack
def main (args : List String) : IO Unit := do
  let v ← Lean.PaperLean.OLeanPack.verify args[0]!
  let w ← Lean.PaperLean.OLeanPack.whyIgnored args[0]!
  IO.println s!"verify: [{v}] ignored: [{w}]"
EOF
check_dir() {
  [ ! -e "$OUT/..paperlean-publish.lock" ] || fail "a second lock file ..paperlean-publish.lock was created"
  local n; n=$(find "$OUT" -maxdepth 1 -name '*paperlean-publish.lock' | wc -l)
  [ "$n" = 1 ] && [ -f "$OUT/.paperlean-publish.lock" ] || fail "$1: expected exactly .paperlean-publish.lock, found: $(ls -a "$OUT")"
}
# round <label> <env of writer 1 or ""> <env of writer 2 or "">: writer 1 writes `pack.paperlean` from a, writer 2
# `./pack.paperlean` from b, concurrently
round() {
  local label=$1 e1=$2 e2=$3
  (cd "$OUT" && env $e1 lean --run "$TMP_DIR/pack.lean" pack.paperlean "$SRC/a") > "$TMP_DIR/w1.out" 2>&1 &
  local p1=$!
  (cd "$OUT" && env $e2 lean --run "$TMP_DIR/pack.lean" ./pack.paperlean "$SRC/b") > "$TMP_DIR/w2.out" 2>&1 &
  local p2=$!
  wait $p1 || fail "writer 1 failed ($label): $(cat "$TMP_DIR/w1.out")"
  wait $p2 || fail "writer 2 failed ($label): $(cat "$TMP_DIR/w2.out")"
  capture lean --run "$TMP_DIR/verify.lean" "$OUT/pack.paperlean"
  check_out_contains "verify: [] ignored: []"
}

# Part 1: ordinary writers (where directories can be locked, every writer still takes the one lock file)
for r in 1 2 3 4; do round "ordinary $r" "" ""; done
check_dir "ordinary writers"

# Part 2: mixed writers
cat > "$TMP_DIR/nodirlock.c" <<'END'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
/* An exclusive flock of a directory fails with EBADF, as on NFS; every other flock is the real one. */
typedef int (*flock_t)(int, int);
int flock(int fd, int op) {
  static flock_t next;
  if (!next) next = (flock_t)dlsym(RTLD_NEXT, "flock");
  struct stat st;
  if ((op & LOCK_EX) && fstat(fd, &st) == 0 && S_ISDIR(st.st_mode)) {
    const char * log = getenv("NODIRLOCK_LOG");
    if (log) { int l = open(log, O_WRONLY | O_CREAT | O_APPEND, 0644); if (l >= 0) { (void)!write(l, "x", 1); close(l); } }
    errno = EBADF;
    return -1;
  }
  return next(fd, op);
}
END
preload_cc "$TMP_DIR/nodirlock.so" "$TMP_DIR/nodirlock.c"
NODIR="LD_PRELOAD=$TMP_DIR/nodirlock.so NODIRLOCK_LOG=$TMP_DIR/nodirlock.log"
for r in 1 2 3 4; do
  round "mixed $r: writer 1 cannot lock directories" "$NODIR" ""
  round "mixed $r: writer 2 cannot lock directories" "" "$NODIR"
done
[ -s "$TMP_DIR/nodirlock.log" ] || fail "the writers without directory locks never tried to lock the directory (shim not used)"
check_dir "mixed writers"
echo "mixed-writer part ran: $(wc -c < "$TMP_DIR/nodirlock.log") directory locks refused"
