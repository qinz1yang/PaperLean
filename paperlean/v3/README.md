# PaperLean V3 dual-kernel adapter

Use `paperlean stock-adapt-v3` on a completed build to verify a source file or a batch of modules. PaperLean checks Stock Lean 4.36.0 and can also check the Stock export with the pinned two-thread nanoda replay at its normal 16 MiB worker stack size. The driver returns a proposal. The workspace owner checks that the source and dependency generation still match before publishing the result. The driver never writes the Lean source.

## Build a private overlay

Run with Python 3.11 or newer. Start with a separate writable copy of the PaperLean 0.2.8 runtime. The original release and Stock toolchain stay read-only.

```sh
paperlean/v3/install.sh "$PRIVATE_RUNTIME" "$STOCK_ROOT"
export PAPERLEAN_STOCK_ROOT="$STOCK_ROOT"
export PAPERLEAN_STOCK_RECEIPT_DIR="$PRIVATE_STATE/receipts"
export PAPERLEAN_STOCK_RECEIPT_KEY="$PRIVATE_STATE/verifier.key"
"$PRIVATE_RUNTIME/shared/lean/bin/paperlean" build --stock-adapt-v3
```

The key file contains at least 32 random bytes with mode 0600. Keep it outside the project and receipt tree. If both store settings are absent, the process uses an ephemeral in-memory signing key and store. The build flag adds one JSON result per built root-package module after a successful normal build. Omitting the flag preserves ordinary builds. A failed Stock gate gives a nonzero exit.

The installer builds the Lake hook, native extractors, declaration checker and `pl-analyze-nanoda`. The separate Stock metadata reader is statically linked against the Stock release. It only parses the module header and reads import edges. The Stock compiler must accept the exact proposed bytes for either certificate. The source checkout retains V3's compiler lock and rule catalog.

## Choosing the checks

| Request | Behavior |
| --- | --- |
| Stock only, the default, or `--nanoda-mode off` | Check Stock and use Stage 1 if needed. |
| `--check-nanoda` or `--nanoda-mode auto_repair` | Require both kernels. Try Stage 2 after a nanoda rejection of a Stock-passing image. |
| `--nanoda-mode report_only` | Check nanoda and keep the Stock result. A rejection has one divergence entry and no dual receipt. |

The same flags work on `paperlean build --stock-adapt-v3`. JSON requests accept `check_nanoda` and `nanoda_mode`. An explicit mode can enable checking by itself. If both fields are supplied, they must agree about enabling nanoda.

```sh
paperlean stock-adapt-v3 --source Proof.lean --check-nanoda
paperlean stock-adapt-v3 --request - <<'JSON'
{"check_nanoda":true,"max_workers":4,"modules":[{"source":"A.lean"},{"source":"B.lean"}]}
JSON
```

A batch uses a frozen build. The adapter checks independent modules concurrently in private scratch directories, with four workers by default. The optional `max_workers` is an integer from 1 to 32. Module fields override shared defaults. The batch returns ordered `results` and the conjunctions of the per-module `stock_verified` and `nanoda_verified` flags. Lake prints the individual results in module-name order. A failure gives a nonzero exit. A proposal is never installed as a dependency of another module by this command.

## Worker interface

The worker sends one JSON object to `paperlean stock-adapt-v3 --request -`. Python callers add the runtime root to the module search path and call `paperlean_v3_builtin.adapt(request)`. The standalone API accepts a JSON file instead of stdin as well.

```json
{
  "project_root": ".",
  "module": "Proof",
  "source": "Proof.lean",
  "setup": ".lake/build/ir/Proof.setup.json",
  "olean": ".lake/build/lib/lean/Proof.olean",
  "lean_path": [".lake/build/lib/lean"],
  "lean_args": [],
  "weak_lean_args": [],
  "timeout_s": 900
}
```

* Supply the expanded setup JSON object or file, the normal dependency search path, and the original build object when available. Lake expands compact setups in the build process. Use a separate plugin-free `stock_setup`, `stock_cwd` and `stock_lean_path` for a distinct Stock build tree. Setup options and module mode must agree. The build owner freezes this generation through verification.
* Bind immutable inputs with `pre_sha256`, optionally `source_bytes_b64` or Python `source_bytes`, and optionally the verifier's `transitive_import_olean_closure_sha256`. Supply auxiliary file paths in `observed` for macros or other elaboration code with external inputs. The verifier does not trace arbitrary IO. The optional `heartbeats` object or path contains format-1 allocation intervals. A label or threshold cannot certify Stock acceptance.
* The per-request settings `stock_lean_root`, `receipt_dir` and `receipt_key_file` take precedence over the environment. The build service owns these paths. Timeouts cap individual compiler or frontend operations. The caller owns the deadline and cancellation for the entire request.
* A `native_pass` leaves all bytes intact. A definite rejection first enters the local rule engine. Only unresolved Stock diagnostics localized to deep proofs can invoke `pl-export-proof-dag --only-decls`. The driver uses the original filename with immutable stdin for full compiles, with every new object in private scratch.
* Both repaired objects must match the fresh original's named public and private theorem types by `Expr.equal`. The worker's preloaded imports can select different typeclass instances, so only the supplemental comparison against its existing object uses `pl-verify-decls --worker-baseline` to skip type equality. Both comparisons require unchanged module mode, named theorem set and universe parameters, and reject new axioms and added `sorryAx` across generated and user declarations.
* An `adapted_pass` carries `adapted_bytes_b64` and a signed receipt for `post_sha256`. The result exposes a deterministic rule IR digest. Raw heartbeat samples remain separate from that digest. A repair-cache hit still needs fresh compiler and declaration checks. The HMAC covers the source, Stock commit, setup and options, and actual compiled import closure. A post-image with the same verification inputs can reuse that receipt.
* The optional `nanoda` verdict applies to the original bytes. Supply `nanoda_results` as an object keyed by lowercase source SHA-256, with values `"pass"` or `"fail"`. A nonempty map must cover the original or repaired bytes. Only a failure for the Stock-accepted image can produce a `nanoda_only_divergences` entry.
## Replay, repair and receipts

On a receipt miss, PaperLean and Stock can compile concurrently. Once the fresh Stock object exists, `pl-verify-decls` checks declarations while a separate task prepares the export and runs nanoda. The result's `timings_ns` records monotonic start and finish times per source image, including the `stock`, `declarations`, `selection`, `leanexport` and `nanoda_bin` intervals. Times and the adapter's scratch paths are excluded from signed evidence.

The exporter visits named safe module declarations and their dependencies. Lean shares alpha-equivalent terms using the first binder spelling encountered. A module in isolation can therefore pass even when the same proof fails in a project export. The declaration reader selects witnesses with matching open lambdas and different binder names in same-package transitive imports. Sorted witnesses precede sorted module roots. If the witness set changes after repair, both the original and the new contexts must replay successfully. The signed `nanoda_check` uses the new image's own context. A project-wide export can have other roots and should still be checked at the final project gate.

Stage 2 uses the rejected Stock object and export, including when Stage 1 already edited the proof. The precompiled analyzer classifies projections and locates their source ranges. `nanoda_repair.py` changes only the proof spans.

| Rule | Proof change |
| --- | --- |
| KRULE-1 | Generalize a projected producer and relevant laws, then prove congruence in `as_aux_lemma`. |
| KRULE-2 | Express the defining equation locally using reflexivity and one-sided unfolding. Generalize the producer and rewrite the endpoints in an auxiliary proof. This avoids adding a named equation theorem. |
| KRULE-3 | Generalize the producer in the transport facts and goal before proving the auxiliary result. |
| KRULE-4 | Split a field equality through the common variable using `Eq.trans`. |

A protected recursive type (`KBOUNDARY-1`), ambiguous or unsupported proof (`KBOUNDARY-2`), or failed candidate check or rescan (`KBOUNDARY-3`) prevents publication of the entire module. See `uncovered_boundaries` and `diagnostics`. The classifier is heuristic. Every candidate needs real compiler and checker acceptance. Missing tools, inconsistent inputs, incomplete exports and timeouts fail closed.

The compatibility `stock_receipt` retains the four Stock inputs. A successful replay also yields `nanoda_verified=true` and an HMAC-authenticated `dual_receipt` with the exact same source, Stock commit, setup/options digest and transitive import closure, plus the pinned nanoda and leanexport SHA-256 values and replay evidence. A Stock-only receipt cannot authorize dual acceptance. A valid dual receipt for the current source skips compilation, export and replay and preserves source bytes, inode and modification time. The metadata reader still checks the live closure.

The optional `nanoda_before` describes the rejected image with shell-style exit code 134 for stack overflow. The verified proposal carries `nanoda_check` for its post-image, the rule list and `declaration_check`. The additional `nanoda_previous_context` describes a successful second replay when needed. An external diagnostic never authorizes a receipt.

## Tests

Run with a private scratch directory for `TMPDIR`.

```sh
python3 -B paperlean/v3/lean_extractor/test_native.py "$PRIVATE_RUNTIME" "$STOCK_ROOT"
python3 -B paperlean/v3/tests/declarations.py "$PRIVATE_RUNTIME/shared/lean"
python3 -B paperlean/v3/tests/test_nanoda.py -v
python3 -B paperlean/v3/tests/test_nanoda_repair.py -v
python3 -B paperlean/v3/tests/dual_kernel.py "$PRIVATE_RUNTIME" "$STOCK_ROOT"
python3 -B paperlean/v3/tests/parallel.py "$PRIVATE_RUNTIME" "$STOCK_ROOT"
A3_STOCK_LEAN="$STOCK_ROOT/bin/lean" A3_PAPERLEAN="$PRIVATE_RUNTIME/shared/lean/bin/lean" \
  python3 -B paperlean/v3/tests/test_dataflow.py -v
python3 -B paperlean/v3/tests/live.py "$PRIVATE_RUNTIME" "$STOCK_ROOT"
```

The live test uses an unchanged held-out V3 input, checks the original Stock rejection, and compares two independent repairs with disjoint receipt stores. It also checks zero-touch native acceptance, separate nanoda reporting, post-image receipt reuse and standalone Stock compilation.
