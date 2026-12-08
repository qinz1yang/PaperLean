# PGO profile of the PaperLean 0.2.5 Linux release

`profile.profdata.zst` is the merged LLVM IR instrumentation profile (`llvm-profdata merge`, LLVM 23.1.1)
of the Linux x86-64 release toolchain of PaperLean v0.2.5-lean4.36.0. That toolchain was built from the source
tree of the tag `v0.2.5-lean4.36.0` (tree `1f49aa19fd9b8521f0885fae27b400c5ea052b9b`) with its sources at
`/srv/b/rel-pgo/src` and its build at `/srv/b/rel-pgo/build`, and trained on Mathlib modules (Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), `paperlean prepare` and the server tests.

Decompressed: 104,902,032 bytes, sha256 `c9f8a54f972708091bf90856dc373361653f7c33dfb7c08c094aef1376e0c42a`.

`.github/workflows/linux-aarch64.yml` builds the Linux aarch64 toolchain of the same source with this profile,
at the same paths.
