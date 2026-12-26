# [L] Scope --changed Lean verdicts to affected families and parallelize Charon

## Goal

Eliminate the full-repo escalation in `just prove lean --changed` so single-family Rust and Lean edits translate, build, replay, and check verdicts only for affected families (5x-10x faster inner loop):
1. Make `--changed` verdicts delta-scoped (translating only `admin/lean-translations` families, replaying only affected replay groups, and updating only affected theorems in `benchmarks/lean-proofs*`, with automatic full-repo fallback when policy, foundation, or allowlist files change, while keeping full strict verification on nightly and release gates).
2. Fix [kixel-ai/rind#2644](https://github.com/kixel-ai/rind/issues/2644) (`admin/lean-modules` seeding `Rind.Keccak` before the reverse-importer walk on `kernel-replay.lean` edits) and [kixel-ai/rind#2646](https://github.com/kixel-ai/rind/issues/2646) (`admin/lean-translations` stopping at missing generated `<Family>.{Funs,Types}` on cold checkouts instead of walking tracked `<Family>/{Funs,Types}External.lean`).
3. Split Charon's `CARGO_TARGET_DIR` per target triple (`x86_64`, `aarch64`, `armv7`, `portable`, `mcu`) so cross-target extractions stop serializing on one Cargo directory lock and reuse warm incremental Cargo artifacts (keeping Charon itself uncached, since `admin/translation-cache.sh` deliberately avoids partial-input `.llbc` caching that could miss transitive Rust helpers or macros).
4. Narrow Rust-to-family mapping in `admin/lean-modules` for leaf primitive modules using verified Rust import-closure / extraction manifests plus `admin/test-scope.toml`, while keeping conservative full-target or full-repo fallback for shared/cross-cutting files (`lib.rs`, `low/mod.rs`, `low/macros.rs`, `low/generic/`, `low/<arch>/{mod,cpu}.rs`, or any unmapped file).

Non-goals: weakening full nightly `mode: push` / Sunday `mode: full` / release-gate soundness or unused-allowlist enforcement, replacing Lean kernel replay, or duplicating [decompose-admin-prove](/quest/m0/proof-ergonomics/decompose-admin-prove.md) or parallel-lean-replay-tails.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` inner-loop & DAG audit): ✅ make `--changed` verdicts delta-scoped for routine Rust and Lean edits, with automatic full-repo fallback when foundation/policy/allowlist files change and full global sweeps on nightly (rejected: keeping full 56-family verdicts on every `--changed` run). Also settled in review: ✅ exclude `admin/kernel-replay.lean` from `verdicts-full` so checker-only edits run fixtures + `Rind.Keccak` on `--changed` and leave full-repo replay to `main`'s nightly run (rejected: keeping `admin/kernel-replay.lean` in `verdicts-full` on `--changed`; requiring a manual full `admin/prove lean` run before landing).

Evidence: `admin/lean-modules:484` unconditionally adds `"verdicts"` whenever any Lean or Rust module is affected; `admin/prove:4965-4970` then bypasses `admin/lean-translations` to extract all 56 Charon/Aeneas families (48 of 62 invocations serialized on one `CARGO_TARGET_DIR=$prove_target` lock, with Charon itself uncached in `admin/translation-cache.sh`), adds `default_libraries` (`Rind`) to `lake_build`, replays the full repo closure, and runs `admin/lean_dependencies.py` across all 575 theorems (`289.1s` single-threaded in nightly run `51653317889`). In addition, `admin/lean-modules:343-348` only narrows `mlkem|mldsa|slhdsa` and `argon2|blake2b` (85 of 956 `.rs` files).

Implementation guidance:
1. **Fix cold-checkout translation discovery & checker-edit over-seeding**:
   - In `admin/lean-translations`, whenever a referenced generated `<Family>.Funs` or `<Family>.Types` is absent on disk, also walk the tracked `<Family>/{Funs,Types}External.lean` beside it ([kixel-ai/rind#2646](https://github.com/kixel-ai/rind/issues/2646)). Add a cold-checkout test in `admin/lean-translations-test` asserting `Rind.Aarch64.SlhDsaGlueSpec` discovers its full family closure with zero generated files present.
   - In `admin/lean-modules`, remove the early `seeds.add(SAMPLE)` before the importer walk when only `admin/kernel-replay.lean` changes ([kixel-ai/rind#2644](https://github.com/kixel-ai/rind/issues/2644)), letting the end-of-function fallback select `Rind.Keccak` alone so replay-checker edits test fixtures + `Rind.Keccak` instead of 691 modules.
2. **Delta-scoped `--changed` verdicts (`admin/lean-modules`, `admin/prove`, `admin/lean_dependencies.py`)**:
   - Distinguish `checks.add("verdicts-delta")` (normal Rust/proof module edits) from `checks.add("verdicts-full")`, defining `verdicts-full` directly from the existing `CHECKS["verdicts"].paths` list in `admin/lean-modules` (covering `admin/lean_foundations.py`, `admin/lean-reviewed`, `proofs/allowed-axioms*`, `admin/lean_dependencies.py`, `admin/lean_axioms.py`, `admin/lean_source.py`, `admin/s2n_fork.py`, `admin/lean-copies`, `admin/translation-cache.sh`, `admin/proof-quotes`, `admin/hol-axioms*.toml`, `thirdparty/s2n-bignum/RIND.md`, `benchmarks/verified*`, and any sharded `admin/foundations.d/` / `proofs/allowed-axioms.d/` directories) plus `proofs/lean-toolchain` and `proofs/lake-manifest.json` — explicitly **excluding** both `admin/kernel-replay.lean` (so replay-checker-only edits run fixtures + `Rind.Keccak` per item 1 above and leave the full-repo replay to `main`'s nightly run, as `admin/lean-modules`'s `left` already reports) and `benchmarks/lean-proofs*` (so a delta run's own updated snapshot does not cause the author's next `--changed` run to escalate to all 56 families).
   - Under `verdicts-delta`: run `admin/lean-translations` for only the affected modules/targets; run `lake build` and `kernel-replay.lean` only over the replay groups containing affected modules/theorems; compute verdicts in `admin/lean_dependencies.py --delta` only for pinned theorems reachable from `affected`, merging the updated theorem entries into the committed `benchmarks/lean-proofs*` snapshot (preserving unchanged theorems and leaving global unused-allowlist rejection and `inputs` digest refresh to `verdicts-full` and nightly).
   - Preserve exact full-graph semantics on `verdicts-full`, `just prove lean`, `PROVE_REFRESH_SUMMARY=1`, and nightly/release workflows.
3. **Per-triple Charon `CARGO_TARGET_DIR` (`admin/prove`)**:
   - Partition `prove_target` by target triple (`$PWD/target/prove-${toolchain:0:16}/${triple}`) so `x86_64`, `aarch64`, and `armv7` Charon extractions run concurrently without Cargo directory lock contention and keep warm incremental Cargo builds across runs. Do **not** add a partial-slice `.llbc` cache (per `admin/translation-cache.sh`, Charon compiles the crate including transitive macros and helpers, so caching `.llbc` on anything narrower than all of `rind/src/` + `build.rs` + manifests risks proving stale code; Aeneas's existing `.llbc -> .lean` cache already caches translation once Charon emits `.llbc`).
4. **Sound Rust-to-family mapping (`admin/lean-modules`)**:
   - Narrow `rind/src/**/*.rs` to owning Aeneas families using extraction manifests (`proofs/extract/*.toml` if [decompose-admin-prove](/quest/m0/proof-ergonomics/decompose-admin-prove.md) has landed, or `admin/prove` extraction roots) combined with Rust's module/import graph (or `admin/test-scope.toml` family groups verified against `use crate::...` reachability), **always** falling back conservatively to all families of the target (or all 56 families for shared layers) whenever a diff touches shared/cross-cutting code (`rind/src/lib.rs`, `rind/src/low/mod.rs`, `rind/src/low/macros.rs`, `rind/src/low/generic/`, `rind/src/low/<arch>/{mod,cpu}.rs`, `Cargo.toml`, `build.rs`) or any unmapped file.
   - Add unit tests in `admin/lean-modules-test` verifying single-family narrowing on leaf files (`low/x86_64/aes_gcm.rs`, `mid/chacha20.rs`, `high/rsa.rs`), conservative fallback on `low/macros.rs` / `low/mod.rs` / `low/generic/`, `verdicts-full` triggers for every non-excluded entry in `CHECKS["verdicts"].paths` (such as `admin/hol-axioms.toml` and `admin/s2n_fork.py`, while confirming `benchmarks/lean-proofs*` does not escalate to `verdicts-full`), and `#2644` (`admin/kernel-replay.lean` alone running fixtures + `Rind.Keccak`).
5. **Verify**:
   - Note: `admin/lean_dependencies.py` is under `.github/CODEOWNERS` (coordinate `@kixelated` approval per `CONTRIBUTING.md#signed-foundations`).
   - Run `admin/lean-modules-test`, `admin/lean-translations-test`, `admin/test-lean-dependencies`, `just ci`, and verify on Linux that `just prove lean --changed` on a single-family leaf proof/Rust edit translates only that family and matches full-run verdicts for every affected theorem.

## Hosts

- linux - Charon, Aeneas, Lake, and kernel replay run on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2644](https://github.com/kixel-ai/rind/issues/2644)
- [#2646](https://github.com/kixel-ai/rind/issues/2646)

## Related

- [Decompose the 7,437-line admin/prove Bash monolith into modular Python](/quest/m0/proof-ergonomics/decompose-admin-prove.md) - moves Charon extraction specs into `proofs/extract/*.toml`
- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - pairs naturally with delta verdict updates touching only affected shards
- [Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) - removes `git check-ignore` dependence in `admin/lean-translations`
