# PaperLean Interface & Prepare Contract

This document specifies what `paperlean prepare`, `paperlean status`, `paperlean env`, and
`paperlean build --official-heartbeats` write, how each output is validated and invalidated, and
what concurrency and failure guarantees hold.

## What `paperlean prepare` writes

`paperlean prepare` never writes inside `.lake/packages/`. It works when `.lake/packages/` is
read-only (`chmod -R a-w`). Every path it writes is in one of two locations (plus Lake's own
workspace configuration cache if `lakefile.lean` needs elaborating):

1. **Workspace data directory (`<workspace>/.lake/paperlean/` and its lock file):**
   - `<workspace>/.lake/paperlean-lock.paperlean`: workspace lock file serializing commands that
     mutate prepared data against builds that read it.
   - `<workspace>/.lake/paperlean-lock-build.paperlean` and `paperlean-lock-gate.paperlean`: a build
     holds the first (shared) exactly while it holds the lock; the second is held for a moment around
     every taking and releasing of both, so that a refused command names its reason exactly (another
     command changing the data, or a build using it). Like the lock file, they are never deleted.
   - `env.json`: atomic manifest listing the workspace's active prepared data (version, build ID,
     Lean githash, target platform, cache root, pack bindings, import image, native manifests,
     root packs).
   - `hashes.paperlean`: incremental file-identity and content-hash record of workspace artifacts.
   - `bind/*.paperlean`: per-package bindings mapping shared cache packs to this workspace's files
     and their recorded stat identities.
   - `image-<stamp>/image.paperlean` and `image-<stamp>/image.paperlean.checked.json`: prebuilt
     import state image and its verification receipt.
   - `root-<stamp>/root.paperlean` (and delta packs): root-package packs when `--all` or
     `paperlean build --prepare` is used.
   - `<workspace>/.lake/paperlean-heartbeats.paperlean/`: per-module heartbeat records and cached
     official-check verdicts written by `paperlean build` (cleaned by `paperlean clean`).

2. **Shared cache (`$PAPERLEAN_CACHE_DIR`, or `$XDG_CACHE_HOME/paperlean`, or `~/.cache/paperlean`,
   falling back to `<workspace>/.lake/paperlean/cache`):**
   - `prepared/<build>/pack/<pkg>-<hash>/pack.paperlean`: content-addressed olean packs.
   - `prepared/<build>/native/<pkg>-<hash>/`: compiled native libraries, manifests, symbol tables,
     and `native.json` receipts.
   - `prepared/<build>/objects/`, `inputs/`, `slots.json`, `slots.lock`, `cache.lock`, `locks/`,
     `users/`, `used/`: shared object cache, source header cache, address-slot table, lock files,
     and garbage-collection metadata.
   - `toolchain-packs/`: shared olean pack of Lean's own standard library.

Default per-user caches (`$XDG_CACHE_HOME/paperlean` / `~/.cache/paperlean`, when
`PAPERLEAN_CACHE_DIR` is unset) are protected at mode `0700`. Missing components of
`XDG_CACHE_HOME` are created with mode `0700`. Existing parents that are non-sticky and writable by
group or others (or have a POSIX ACL granting write access to another principal) are refused rather
than modified; set `PAPERLEAN_CACHE_DIR` explicitly for a shared directory.

## Failure atomicity

- `paperlean prepare` exits `0` only when all requested packs, bindings, and the import image have
  been written and verified, and `env.json` has been atomically renamed into place.
- If any required step fails (including writing or verifying a requested import image), `prepare`
  exits non-zero, cleans up the failed run's staging directories and unreferenced bindings, and
  leaves the previous valid `env.json` and its files intact (or leaves no `env.json` if none
  existed). Readers never see a half-written `env.json` or half-written import image. (An import
  image is intentionally omitted only when there are no dependency modules, no packs, or
  unimportable dependency artifacts that `prepare` already warned about.)

## Per-output invalidation and fallback

Every accelerated input is validated before use. On any stale, changed, or missing input, `lean`
and `paperlean build` fall back to disk (or report a standard Lean error if a required `.olean`
file itself was deleted) — never a crash and never a wrong result:

- **Olean packs and bindings (`LEAN_OLEAN_PACK`):** Each entry records the file's inode, size,
  mtime, and ctime (excluding device number for network filesystems), plus the expected Lean
  githash. Any change to those fields (including a `chmod`, replacement, or symlink retargeting)
  invalidates the affected module chain; all parts of that module (`.olean`, `.olean.server`,
  `.olean.private`, `.ir.sig`, `.ir`) are read consistently from disk, or the fast import falls
  back cleanly to standard import.
- **Import image (`LEAN_IMPORT_IMAGE`):** Bound by pack checksums and mapped address ranges to its
  pack set. `paperlean status`, `paperlean env`, and Lake's prepared-data loader validate the exact
  active pack list against the image's `.checked.json` receipt before exporting `LEAN_IMPORT_IMAGE`;
  when `LEAN_IMPORT_IMAGE` is passed directly to `lean`, the loader verifies that every pack
  referenced by the image is currently mapped at its matching checksum and address range. If packs
  change or the image is missing, damaged, or mismatched, `lean` ignores the image and folds imports
  normally.
- **Native libraries (`PAPERLEAN_NATIVE_LIBS`):** Validated by content hashes and regular-file
  identities recorded in `native.json` and the library manifest; cached native object units are
  additionally checked against per-unit build-spec and byte-digest receipts before linking. Any
  changed module or damaged library falls back to the Lean interpreter with identical results.
  (Shared `PAPERLEAN_CACHE_DIR` caches assume trusted cache producers — do not point
  `PAPERLEAN_CACHE_DIR` at a directory writable by untrusted users.)
- **Build / version mismatch:** `env.json` checks format, PaperLean version, build ID, Lean
  githash, and target platform. Data from another build is ignored.

## `paperlean status`

- `paperlean status` checks `env.json` validity and build match, pack usability (`whyIgnored`),
  per-package binding staleness (how many packed modules changed since packing via `stat`),
  import-image receipt and pack match, native-library receipt validity, and root-pack staleness.
- `paperlean status --verify` additionally reads packs and the import image in full to verify their
  internal checksums and structure.

## `paperlean env`

`paperlean env` exposes validated acceleration variables for external build tools and scripts:

- `paperlean env [-0 | --json]` (no command): checks that prepared data exists and is fresh and
  usable, then prints **only** the prepared-data variables (`LEAN_OLEAN_PACK`,
  `LEAN_IMPORT_IMAGE`, `PAPERLEAN_NATIVE_LIBS`, `PAPERLEAN_DATA`, and `PAPERLEAN_DATA_ID` — an
  identity digest of the active prepared data for cache keying), all with absolute paths.
  - Default format: one `KEY=VALUE` line per variable.
  - `-0`: NUL-separated `KEY=VALUE\0` records.
  - `--json`: a single JSON object.
  - Exit codes: `0` = valid data printed; `1` = missing or stale (re-run `paperlean prepare`);
    `2` = error (bad arguments, invalid workspace, unreadable/corrupt `env.json`). On exit `1` or
    `2`, nothing is printed to stdout.
- `paperlean env [--strict] [--] <command> [args...]`: runs `<command>` with Lake's environment
  augmented with the validated prepared-data variables, passing through arguments and exit status.
  If prepared data is missing or stale, it warns on stderr and runs with the plain Lake environment
  (never handing out stale variables silently); with `--strict`, it exits `1` (or `2` on error)
  without running `<command>`.

## Symlinked `.lake/packages`

Workspaces whose `.lake/packages` directory or individual package directories are symbolic links
(including multiple workspaces sharing one real dependency tree and one `PAPERLEAN_CACHE_DIR`)
are supported directly without rewriting `LEAN_PATH`. Pack roots, bindings, `--setup` artifact
paths, and native libraries match by canonical (`realpath`) directory while still verifying the
exact file identities through the selected path. Retargeting a symlink to different files or
leaving a dangling symlink invalidates the affected entries immediately.

## Official-heartbeat checking (`paperlean build --official-heartbeats`)

Because PaperLean's native code and prebuilt states allocate fewer heartbeats than official Lean's
interpreter, a declaration very close to `maxHeartbeats` can pass in PaperLean while timing out in
official Lean:

- During `paperlean build`, `lean` records each declaration's start heartbeats, end heartbeats, and
  effective `maxHeartbeats` into `<workspace>/.lake/paperlean-heartbeats.paperlean/<module>-<traceHash>.json`
  (never into `.olean` files, leaving official compatibility and mixed imports unchanged), keyed by
  Lake's exact build trace hash. Records are published via an exclusively created, collision-retried
  temporary file in the destination directory; when `--official-heartbeats` is requested (or when
  `PAPERLEAN_HEARTBEATS_FILE` is set directly), publication failure fails the compile rather than
  silently accepting a missing or older record, while default `paperlean build` warns, unlinks any
  stale same-key record, and continues. Incremental reuse keeps the record; rebuilding renews
  it; `paperlean clean` removes it. Set `PAPERLEAN_HEARTBEATS=0` to disable recording.
- In empirical screening mode (`paperlean build --official-heartbeats`, `=report`, `=recheck`, or
  `=rebuild` with `thresholdPermille > 0`), declarations exceeding the empirically calibrated
  threshold (`25%` of their effective `maxHeartbeats` limit, calibrated on full Mathlib v4.36.0)
  **or** with a lowered `maxHeartbeats` (`< 200000`, where pre-evaluated native package constants
  can make PaperLean's count small even when official Lean times out) are flagged for official
  re-check. Unflagged modules are reported as `"below_threshold"` (`verification: "estimated"`),
  distinct from `"official_passed"` (`verification: "official"`).
- In exact mode (`--official-heartbeats=exact` or `PAPERLEAN_HEARTBEAT_THRESHOLD_PERMILLE=0`),
  every built module is checked with official Lean independently of whether its record contains any
  flag (including empty records, unlimited `maxHeartbeats 0` intervals, and unrecorded modules).
- Re-checked modules run under a verified official Lean `v4.36.0` binary (from elan
  `leanprover/lean4:v4.36.0` or `PAPERLEAN_OFFICIAL_LEAN`, verified by `--print-prefix`,
  `--version`, `--githash`, non-PaperLean prefix/import probes, and content fingerprints of the
  binary and core shared libraries). The child environment (`LEAN_SYSROOT`, `LEAN_PATH`, `PATH`,
  and `LD_LIBRARY_PATH`/`DYLD_LIBRARY_PATH`) is constructed strictly from the verified official
  prefix so the official compiler never loads PaperLean's runtime libraries or stdlib. Cached
  verdicts (`format: 9`) are bound to the verified compiler identity, `traceHash`, `.olean` digest,
  a content digest of the effective official child environment (without persisting raw variable
  names or values), current source/import/plugin/dynlib contents (resolved via Lean's actual header
  parser and compiled `.olean` transitive imports across workspace, `LEAN_PATH`, and official
  sysroot, failing closed without caching when any direct or transitive import cannot be resolved),
  effective official invocation (`weakLeanArgs`, `leanArgs`, and current workspace `ModuleSetup`),
  and kernel-observed external elaboration inputs (including content hash, symlink targets, and stat
  metadata, verified stable between pre-read syscall entry and post-exit so mid-run mutations
  decline publication/reuse). The kernel syscall tracer is currently built for x86-64 Linux only;
  on Linux aarch64, official checks take the fail-closed untracked fallback and do not cache
  verdicts across runs, so flagged modules are re-checked on each build. Reports also record
  diagnostic source positions `(posLine, posCol)` against each declaration's recorded source range
  `(line, col)..(endLine, endCol)`. Per-declaration status reports `"official_passed"`,
  `"official_failed"` (when an official error falls unambiguously within that declaration's span),
  or `"not_verified"` (when an early import/header error, unpositioned failure, or overlapping
  declaration spans such as macro-generated declarations prevent unambiguous attribution). Reports
  are written to
  `<workspace>/.lake/paperlean-heartbeats.paperlean/official-heartbeats.json` (or
  `--official-heartbeats-report <path>`).
- Lake traces (including `synthetic: true` artifact-cache restores) do not record which compiler
  produced an artifact. Any module without a matching PaperLean heartbeat record is therefore
  reported as `"unknown"`; pass `--official-heartbeats=recheck` or `=exact` to verify it with
  official Lean, or `--official-heartbeats=rebuild` to rebuild it cleanly (bypassing Lake's
  artifact cache) with heartbeat recording enabled.

## Concurrency and NFS limits

- **Supported:**
  - Many concurrent `lean` processes reading prepared packs, bindings, images, and native libraries
    (and writing per-module heartbeat files atomically).
  - Concurrent `paperlean prepare` across *different* workspaces sharing one `PAPERLEAN_CACHE_DIR`,
    including on NFS (file locks use read-write descriptors compatible with NFS byte-range `flock`
    emulation; cache entries, slots, and pack/native publications are lock-serialized and atomic).
  - Running `paperlean env` while other `lean` processes are reading prepared packs.
- **Explicit limits:**
  - Two concurrent `paperlean prepare` (or `prepare` + `paperlean build`) commands in the *same*
    workspace are serialized/refused via `.lake/paperlean-lock.paperlean`.
  - External tools must not mutate `.lake/packages/` while `lean` processes are reading it, and
    must re-run `paperlean prepare` after modifying prepared packages. (If a concurrent change does
    occur, `lean` falls back or fails cleanly without crashing.)
  - On NFS, `paperlean clean --cache` cannot take an exclusive lock on read-only toolchain pack
    files; superseded toolchain packs are conservatively kept rather than unlinked while possibly
    in use.

## Opt-in fork server (`lean --paperlean-serve`, Linux only)

To amortize Lean's process startup across many compiles, PaperLean ships an exact, opt-in fork server
on Linux (`src/util/paperlean_server.cpp`, `src/lake/Lake/PaperLean/Server.lean`):

- **Off by default in `paperlean build`:** `paperlean build` runs fresh `lean` processes unless
  explicitly opted in via `paperlean build --serve` or `PAPERLEAN_LEAN_SERVE=1` (and
  `PAPERLEAN_LEAN_SERVE=0` always disables it). Plain `lake build` never starts a server.
- **Standalone server for external tools (such as orchestrators):**
  1. Start a server in the exact target working directory, resource limits, signal dispositions, CPU
     affinity, and environment (for example, exported by `paperlean env`):
     ```bash
     lean --paperlean-serve /tmp/my-run/lean.sock
     ```
     The socket is created with mode `0600` and published atomically only once the server has
     finished `lean` initialization and is listening. Set `PAPERLEAN_SERVE_IDLE_S=<seconds>` to
     configure the idle shutdown timeout (default `600`), and `PAPERLEAN_SERVE_LOG=1` to log server
     events to stderr.
  2. Point compile clients at the socket with `PAPERLEAN_LEAN_SERVER=/tmp/my-run/lean.sock`.
     Optional `PAPERLEAN_LEAN_SERVER_RUSAGE=<path>` writes a JSON summary of the served child's
     `rusage` (`{"utime_s":...,"stime_s":...,"maxrss_kb":...,"minflt":...,"majflt":...,"served":true}`)
     or `{"served":false}` when the compile ran locally.
  3. Stop the server with `SIGTERM` / `SIGINT` / `SIGHUP`: it stops accepting new requests, drains
     running children, removes its socket, and exits `0`.
- **Exactness and fallback contract:**
  - The server verifies `SO_PEERCRED` (same effective UID) and refuses any request whose
    command line is not an ordinary compile (`-o`, `-i`, `-c`, `-b`, `-R`, `-D`, `--setup`,
    `--json`, `<file>.lean`), or whose executable, loaded libraries, working directory, umask,
    resource limits, signal state, CPU affinity, or server-visible environment differs from the server's own
    (per-module `PAPERLEAN_HEARTBEATS_FILE`/`PAPERLEAN_HEARTBEATS_KEY`, `PAPERLEAN_LEAN_SERVER*`,
    `PAPERLEAN_SERVE_*`, `PWD`, and `_` are excluded from comparison and installed verbatim in the
    forked child; `PAPERLEAN_NATIVE_STATS` is served). All open file descriptors of the client
    (0–2 and any inherited extra descriptors, up to 64) are passed over `SCM_RIGHTS` and installed
    at their exact descriptor numbers. Timing/diagnostic runs (`PAPERLEAN_IMPORT_TIMING`,
    `PAPERLEAN_DIAG_*`), clients with a closed standard descriptor (`0..2`), and clients with more
    than 64 open descriptors are not served and fall back transparently to running fresh.
  - Whenever a server is missing, unreachable, incompatible, refuses a request, or dies before the
    client commits (`GO`), the client transparently falls back to running a fresh `lean` process.
    If the server dies *after* `GO` while a child is running, the child receives `PR_SET_PDEATHSIG`
    (`SIGKILL`) and the client exits `70` without re-running the compile.
  - Signals (`SIGINT`, `SIGTERM`, `SIGHUP`, `SIGQUIT`) sent to a waiting client are forwarded to the
    forked child, and the client exits with the child's status or signal.
  - Because packs, import images, and native libraries are opened lazily inside each forked child
    (never in the server before `fork`), modifying or `chmod`-ing prepared packages while a server
    lives triggers the same stale-data validation and clean fallback as in a fresh `lean`, and
    re-running `paperlean prepare` changes the prepared-data variables so old servers refuse new
    requests cleanly.
  - Heartbeat counts, per-declaration heartbeat files, diagnostics, and `.olean`/`.ilean`/`.c`
    outputs of a served child match a fresh `lean` process.

## Compiler-level caches (option-gated)

Two additional elaboration-level caches are enabled by default in 0.2.6 and can be toggled per file
with `set_option` or per process with environment variables (`0` forces off, `1` forces on):

- `paperlean.defeqCache` (`PAPERLEAN_DEFEQ_CACHE=0/1`, default `true`): deterministic per-thread
  cross-call cache for `.permanent` definitional equality queries under incrementally verified
  metavariable-free `LocalContext`s, guarded against tracing, diagnostics, `trackZetaDelta`,
  `zetaDeltaSet`, and any state/environment/message/assignment side effects.
- `paperlean.tcCrossCmdCache` (`PAPERLEAN_TC_CROSS_CMD_CACHE=0/1`, default `true`): preserves
  context-free persistent typeclass synthesis entries across unrelated instance additions when
  fine-grained `DiscrTree` root-trie and erased-set proofs establish that the instance change cannot
  affect any subgoal of the cached search (disabled when tracing is active or any non-instance
  tracked extension such as `unification_hint` changes).

## Known limitation: cross-process header snapshots with native libraries

Incremental header snapshots (`--incr-header-save` / `--incr-load`) serialize Lean closures
whose native code pointers depend on the loaded address of shared libraries. Because native
libraries (`PAPERLEAN_NATIVE_LIBS`) load at process-specific addresses under ASLR, saving a header
snapshot in one process with `PAPERLEAN_NATIVE_LIBS` and loading it in another process is not
supported in this release.
