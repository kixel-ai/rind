# [S] Fix x86_64 SSE4.1 CPU gating and low-level slice guards

## Goal

Fix a confirmed CPU-capability contract bug and three latent low-level defensive contract gaps in `rind/src/low/`:

1. **Missing `SSE41` gate on `x86_64` `mlkem_rej_uniform_vartime`:** `rind/src/low/x86_64/mlkem.rs:42-51` dispatches to `super::mlkem_rej_uniform_vartime::mlkem_rej_uniform_vartime` under `HaveAvx2::check()`, whose `AVX2_KERNELS` mask (`rind/src/low/x86_64/cpu.rs:581`) omits `SSE41`—yet `mlkem_rej_uniform_vartime.rs:103-126` executes SSE4.1 `pinsrq`, `pinsrd`, and `pblendw` instructions (its own `abi()` test at lines 178-183 explicitly checks `is_x86_feature_detected!("sse4.1")`). This violates the `HaveAvx2` capability-token contract and still selects the SSE4.1 routine when `RIND_CPU_DISABLE_sse41=1` denies SSE4.1.
2. **Defensive low-level wrapper guards:**
   - Assert `input.len().is_multiple_of(24)` in `rind/src/low/aarch64/mlkem_rej_uniform_vartime.rs:55-60` (matching x86_64's `is_multiple_of(12)` and ML-DSA's `is_multiple_of(24)` assertions so trailing bytes are never silently dropped).
   - Assert `output.len().is_multiple_of(8) && output.len() <= 200 && j < 8` in `rind/src/low/x86_64/sha3_keccak8_f1600.rs:74-88` (`Interleaved::store`) so non-multiple-of-8 slices cannot silently truncate tail bytes or exceed bounds.
   - Explicitly document the `iv_len == 12` callee-saved `%rbx` precondition on `compute_iv_stdcall` (`rind/src/low/x86_64/aes_gcm_avx.rs:146-160`, since its non-12-byte branch in `hacl/compute_iv_stdcall.linux.s:18-24` clobbers `%rbx`).

Non-goals: re-proving or rewriting `compute_iv_stdcall`, changing CPU feature tiers on real hardware, or adding new CI runners.

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ group the `SSE41` capability-token fix with the small low-level slice-guard cleanups into one `[S]` `m0` quest (rejected: filing separate `[XS]` quests per one-line fix).

Implementation steps:

1. **Gate `mlkem_rej_uniform_vartime` on `SSE41` (`rind/src/low/x86_64/cpu.rs`, `mlkem.rs`):**
   - Add `SSE41` to `AVX2_KERNELS` in `rind/src/low/x86_64/cpu.rs:581` (removing the redundant `| SSE41` from `ONE_PASS_AVX2` at line 461, and verifying all `HaveAvx2` consumers and Lean CPU-token contracts remain aligned; or if keeping `AVX2_KERNELS` unchanged for minimal proof churn, require both `HaveAvx2::check()` and `HaveSse41::check()` at `mlkem.rs:42-51`—prefer updating `AVX2_KERNELS` if `just prove lean --changed` stays clean, since every x86_64 AVX2 CPU supports SSE4.1).
   - Add a deterministic dispatch regression test (not relying on `SIGILL` on an AVX2 host, where `RIND_CPU_DISABLE_sse41=1` only clears the software feature mask and `pinsrq`/`pblendw` would still execute): assert directly that denying `sse41` prevents `HaveAvx2::check()` (or the `mlkem_rej_uniform_vartime` dispatch predicate) from selecting the SSE4.1/AVX2 rejection sampler, verifying the test fails without the fix and passes with it.
2. **Tighten low-level slice assertions and `compute_iv_stdcall` safety docs:**
   - Add `assert!(input.len().is_multiple_of(24));` in `rind/src/low/aarch64/mlkem_rej_uniform_vartime.rs:55-60` (and confirm `#[cfg(test)]` covers it).
   - Add `assert!(output.len().is_multiple_of(8) && output.len() <= 200 && j < 8);` in `rind/src/low/x86_64/sha3_keccak8_f1600.rs:74-88`.
   - Document the `iv_len == 12` `%rbx`-preservation requirement in the `# Safety` comment on `compute_iv_stdcall` in `rind/src/low/x86_64/aes_gcm_avx.rs:146-160`.
3. **Verify:**
   - Run `just test mlkem sha3 aes`, `just abi-check mlkem sha3`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `x86_64` CPU-disable tests, Lean proof checks, and `just ci`
