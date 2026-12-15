# PGO profile of the PaperLean 0.2.7 Linux release

`profile.profdata.zst` is the merged LLVM IR instrumentation profile (`llvm-profdata merge`, LLVM 23.1.1)
trained by the Linux x86-64 release recipe on the PaperLean 0.2.7 source
(`da214b0cb34d1703e4d5befca63ccce006083d52`), built with its sources at `/srv/b/rel-pgo/src` and its build at
`/srv/b/rel-pgo/build`. It is the plain IR profile only: the x86-64 release's context-sensitive profile and
BOLT are tied to that binary and are not used here.

Decompressed: 106,019,928 bytes, sha256 `99af9ee3bfe9ec17cc1348b72d98995b0c2a7e265e976b3dc1fcd7a705f9fdf9`.

`.github/workflows/linux-aarch64.yml` builds the Linux aarch64 toolchain of the same source with this profile,
at the same paths.
