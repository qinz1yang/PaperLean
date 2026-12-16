# PGO profile of the PaperLean 0.2.7 Linux release

`profile.profdata.zst` is the merged LLVM IR instrumentation profile (`llvm-profdata merge`, LLVM 23.1.1)
trained by the Linux x86-64 release recipe on the PaperLean 0.2.7 source
(`2f74bc13731cae5a8e56eb9409816fe2ddf3e00b`), built with its sources at `/srv/b/rel-pgo/src` and its build at
`/srv/b/rel-pgo/build`. It is the plain IR profile only: the x86-64 release's context-sensitive profile and
BOLT are tied to that binary and are not used here.

Decompressed: 106,019,288 bytes, sha256 `d1f92fbbe479fd27b601a02ce27bbb73602df8ee30ce7a40d1074acebbb8a71c`.

`.github/workflows/linux-aarch64.yml` builds the Linux aarch64 toolchain of the same source with this profile,
at the same paths.
