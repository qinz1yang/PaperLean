# PGO profile of the PaperLean 0.2.7 Linux release

`profile.profdata.zst` is the merged LLVM IR instrumentation profile (`llvm-profdata merge`, LLVM 23.1.1)
trained by the Linux x86-64 release recipe on the PaperLean 0.2.7 source
(`8c815f95d5ef816104243a330d0ae4543df4ba46`), built with its sources at `/srv/b/rel-pgo/src` and its build at
`/srv/b/rel-pgo/build`. It is the plain IR profile only: the x86-64 release's context-sensitive profile and
BOLT are tied to that binary and are not used here.

Decompressed: 106,019,304 bytes, sha256 `843ff06aa7a12651536dd6b259671ae63cd2d9a773742591d0d483bdd0d5ab74`.

`.github/workflows/linux-aarch64.yml` builds the Linux aarch64 toolchain of the same source with this profile,
at the same paths.
