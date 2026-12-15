# [S] Eliminate 240-byte memcpy in consuming digest::Context::finish and benchmark streaming HMAC

## Goal

Eliminate the 240-byte `memcpy` emitted by consuming `digest::Context::finish(self)` in optimized callers after [kixel-ai/rind#2041](https://github.com/kixel-ai/rind/pull/2041) and add a streaming HMAC row to `rind-bench/benches/hmac.rs`, recovering 32-byte SHA-256 performance without regressing larger sizes or changing the consuming API or drop-wiping guarantees.

Non-goals: adding a second non-consuming public finalizer, reverting the consuming API, or relaxing `rind/tests/zeroing.rs` wipe guarantees.

## Plan

- Reproduce the regression on x86_64 Linux in the pinned bench shell (`sh/subshell.sh bench -- swole sim` and `swole bench` on `-p rind-bench --bench sha2`; #2041 regressed SHA-256 32 B from 53.20 ns to 72.46 ns and added +29 instructions / +30 `memcpy` instructions across sizes) and inspect emitted assembly for both the benchmark and an external caller.
- Simple `#[inline(always)]`, borrow splitting, and destructuring did not eliminate the 240-byte copy in a reduced reproducer, so investigate representation, layout, and calling-convention changes (noting `digest::Context` has no destructor and `Computation`/`State` are `Copy` at `rind/src/high/digest.rs:145-179`, while `hmac::Context` owns its key wipe at `rind/src/high/hmac.rs:357`) while keeping `Context::finish(self) -> Digest` unchanged.
- Verify emitted assembly drops the 240-byte `memcpy`, streaming and one-shot equivalence holds, `Clone` and `rind/tests/zeroing.rs` wipe guarantees remain intact, and paired `swole bench` + `swole sim` recover short-input SHA-256/SHA-512 performance without regressing larger sizes.
- Add a dedicated streaming HMAC benchmark row to `rind-bench/benches/hmac.rs` (separate from one-shot `hmac::sign`) and measure it alongside `sha2`.

## Closes

- [#2057](https://github.com/kixel-ai/rind/issues/2057)
