# Copyright (c) 2026 PaperLean contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Public `IO.FS.realPath` must preserve upstream Lean v4.36.0 exception semantics
# (`noFileOrDirectory`, errno 2, on POSIX realpath(3) failures) so official Lean errors
# are never turned into passes.
case "$(uname -s)" in
  Darwin|Linux) run python3 "$TEST_DIR/paperlean/runtime_realpath_errno/run.py" \
    --lean "$(command -v lean)" --out "$TMP_DIR/realpath-errno" ;;
esac
