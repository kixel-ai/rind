# [S] Fix SGX cpuid trap in MCDT detection and remove unchecked SSE3 in x86_64 AES-GCM

## Goal

Prevent `rind/src/low/mcdt.rs` from executing `cpuid` inside Intel SGX enclaves (where `cpuid` traps `#UD` and untrusted host emulation can spoof `MCDT_NO` to disable the MXCSR mitigation), and remove the unchecked `sse3` `#[target_feature]` requirement from `rind/src/low/x86_64/aes_gcm.rs` so every x86_64 `#[target_feature]` attribute is backed by baseline SSE2 or an explicit `cpuid.rs` feature check.

Non-goals: adding an Intel SGX hardware CI runner, changing Intel MCDT mitigation semantics on non-SGX targets, or modifying `x86_64/cpuid.rs`'s existing `cfg!(target_env = "sgx")` fallback.

## Plan

Root causes:
1. `rind/src/low/x86_64/cpuid.rs:129-131` short-circuits `if cfg!(target_env = "sgx") { return found; }` because `cpuid` raises `#UD` inside an SGX enclave and host-emulated `cpuid` results are untrusted. `docs/platforms.md:336` explicitly states that SGX enclaves require Intel's MCDT mitigation (`0x1FBF` in MXCSR). However, `rind/src/low/mcdt.rs:154-191` (`detect_once`, `is_intel`, `reports_mcdt_no`) has no `cfg!(target_env = "sgx")` guard and unconditionally executes `__cpuid(0)` and `__cpuid_count(7, 0/2)` on `x86_64-fortanix-unknown-sgx` (`target_arch = "x86_64"` with `target_feature = "sse2"`), trapping `#UD` on hardware or allowing an untrusted host runtime to forge non-Intel vendor / `MCDT_NO = 1` and disable the mitigation.
2. `rind/src/low/x86_64/aes_gcm.rs:727-735` marks `Counter::new` with `#[target_feature(enable = "sse2,sse3,ssse3")]` solely to call `_mm_lddqu_si128` (SSE3), propagating `sse3` onto `Counter512::new` (`aes_gcm.rs:691`), `Counter512::next4` (`aes_gcm.rs:709`), and `_cipher_avx512` (`aes_gcm.rs:469-471`). `short` (`aes_gcm.rs:154`) and `by8` (`aes_gcm.rs:330`) call `Counter::new`, and `rind/src/low/x86_64/cpuid.rs` (`HaveAesHardware`, `AVX512_AES_GCM`) never checks CPUID leaf 1 ECX bit 0 (`SSE3`). On every modern x86_64 CPU, baseline SSE2 `_mm_loadu_si128` has identical semantics without needing `sse3`.

Implementation steps:
1. **Guard `mcdt.rs` for SGX**:
   - In `rind/src/low/mcdt.rs`, short-circuit `needed()` (or `detect_once()`) on `cfg!(target_env = "sgx")` to return `true` unconditionally without executing `__cpuid` or `__cpuid_count`, since every SGX processor is Intel and untrusted `cpuid` must never disable MCDT.
   - Gate `is_intel()`, `reports_mcdt_no()`, and the `reads_the_vendor` unit test appropriately under `#[cfg(not(target_env = "sgx"))]` (or keep a pure helper tested on all hosts) so SGX builds carry zero `cpuid` instructions in `mcdt.rs` and compile cleanly without dead-code warnings.
2. **Replace `_mm_lddqu_si128` with `_mm_loadu_si128` in `x86_64/aes_gcm.rs`**:
   - In `rind/src/low/x86_64/aes_gcm.rs:730`, replace `_mm_lddqu_si128(bytes.as_ptr().cast())` with `_mm_loadu_si128(bytes.as_ptr().cast())` (matching `short` at line 166).
   - Remove `sse3` from the `#[target_feature(enable = ...)]` lists on `Counter::new` (line 727), `Counter512::new` (line 691), `Counter512::next4` (line 709), and `_cipher_avx512` (line 470).
3. **Add tests and verify**:
   - Add a unit test in `rind/src/low/mcdt.rs` covering the pure detection predicate for SGX vs Intel/non-Intel/`MCDT_NO` inputs.
   - Verify with `just ci`, `admin/ct-vartime`, and `cargo check -p rind --lib --target x86_64-fortanix-unknown-sgx` (if the target stdlib is available in the environment).
