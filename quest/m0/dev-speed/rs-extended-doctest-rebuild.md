# [S] Eliminate redundant rs-extended doctest rebuilds and bound execution separately

## Goal

Eliminate redundant dependency recompilation before `rs-extended` doctests (diagnosing feature-unification drift between `packages` and `libs` after `cargo build --all-targets` and `clippy-driver` wrapping) and bound doctest execution independently of compilation while preserving deadlock detection and verifying that an intentionally stalled doctest still fails promptly.

Non-goals: masking rebuilds with a larger blanket timeout, skipping any crate's doctests, or dropping deadlock detection.

## Plan

Decided 2026-12-15 (maintainer, `/quest-import` of [kixel-ai/rind#2056](https://github.com/kixel-ai/rind/issues/2056)):
- ✅ Diagnose and eliminate redundant dependency recompilation before `rs-extended` doctests and bound doctest execution independently of compilation (rejected: per-crate 5-minute timeout mitigation that masks the rebuild).

- Reproduce and instrument `sh/dispatch.sh`'s `task:rs-extended` (`run timeout 5m cargo test "${libs[@]}" --locked --doc --profile test-fast` at `sh/dispatch.sh:435`), timestamping dependency compilation, rustdoc compilation, doctest execution, and process exit separately.
- Identify why `cargo test "${libs[@]}" --locked --doc --profile test-fast` spent 2m38s recompiling dependencies after `cargo build --all-targets` and `mbx` hits (checking feature-unification drift between `packages` and `libs`, `RUSTC_WORKSPACE_WRAPPER=clippy-driver`, and rustdoc artifact reuse), and align the build so dependencies compile once and rustdoc reuses them.
- Separate compilation from the doctest execution watchdog (for example via `--no-run` or separate compilation vs. execution phases with an independent execution/teardown deadline and a wider overall CI cap), keeping exact crate selection unchanged.
- Verify with both a cold/slow compile run (completes without false execution timeout) and an intentionally stalled doctest negative control (fails promptly with clear timeout attribution).

## Closes

- [#2056](https://github.com/kixel-ai/rind/issues/2056)
