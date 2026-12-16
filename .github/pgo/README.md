# PGO profile of the PaperLean 0.2.7 Linux release

`profile.profdata.zst` is the merged LLVM IR instrumentation profile (`llvm-profdata merge`, LLVM 23.1.1)
trained by the Linux x86-64 release recipe on the PaperLean 0.2.7 source
(`ecc9d3426293449f9e1d101cee6abfded11c069e`), built with its sources at `/srv/b/rel-pgo/src` and its build at
`/srv/b/rel-pgo/build`. It is the plain IR profile only: the x86-64 release's context-sensitive profile and
BOLT are tied to that binary and are not used here.

Decompressed: 106,029,752 bytes, sha256 `de5473c283ea7bae1c28045bfe062a8191d1558c5a88505db8ab787c9786c163`.

`.github/workflows/linux-aarch64.yml` builds the Linux aarch64 toolchain of the same source with this profile,
at the same paths.
