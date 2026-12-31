# [S] Clean up apply_by8 and the last AES-NI hand models on x86_64

## Goal

Finish the cleanup after Slice 4 ([PR #2946](https://github.com/kixel-ai/rind/pull/2946), [#3038](https://github.com/kixel-ai/rind/issues/3038)) for `rind/src/low/x86_64/{aes,aes_gcm}.rs`: retire `AesGcmModel.lean`'s `encrypt` definition and `_mm_aesenc*` from `Simd.lean`, and drop `aes_ctr::apply_by8` and its unused 128-byte padded tail path within `AGENTS.md`'s 20% threshold.

Also resolve the post-Slice-4 review follow-ups in [#3221](https://github.com/kixel-ai/rind/issues/3221): close (via `#[unsafe(naked)] extern "sysv64"` within `AGENTS.md`'s 20% budget) or explicitly document and scope-guard the inlined-copy byte-check gap on `xor_ctr8` and `aes{128,192,256}_encrypt`, and refresh stale Vale-cutoff and `"intrinsics"` documentation. Slice 4 landed the key schedules' provenance and the calling-rule entry in `proofs/docs/trust-base.md`; closing the byte-check gap deletes that entry's note on it.

Non-goals: AVX-512 AES-GCM/GHASH kernels, `aes_gcm_vaes.rs` wrappers, and `GhashModel.lean` retirement (split into [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md)) or the SSSE3/bitsliced `composed` loop (split into [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md)).

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

Decided 2026-12-22 (maintainer, [PR #2514](https://github.com/kixel-ai/rind/pull/2514#issuecomment-7960896265)): ✅ plain Rust is the final form of AES on x86_64 without SSSE3, with constant time checked by `admin/ctgrind` on the release build, as for the portable backend (rejected: assembly with a leakage proof for this tier as later work).

Decided 2026-12-23 (maintainer, [PR #2601](https://github.com/kixel-ai/rind/pull/2601)): ✅ the speed budget is `AGENTS.md`'s, under 20% on the rows [docs/benchmarks.md](/docs/benchmarks.md) publishes, since formal verification comes first (replaces the 3% above).

Split on 2026-12-28 (`/quest-plan` parallel-unblocking audit): AVX-512 AES-GCM/GHASH + `aes_gcm_vaes.rs` wrappers live in [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) and the SSSE3/bitsliced `composed` loop lives in [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md). Whichever of the three `x86-aes-gcm*` siblings lands last deletes `proofs/Rind/X86_64/AesGcmModel.lean` from `admin/lean_foundations.py` once no definitions remain in it.

Decided 2026-12-30 (maintainer, `/quest-import` `#3221`): ✅ fold all four notes of [#3221](https://github.com/kixel-ai/rind/issues/3221) into this quest alongside [#3038](https://github.com/kixel-ai/rind/issues/3038); for Note 1 (inlined-copy byte-check trust gap on `xor_ctr8` and `aes{128,192,256}_encrypt`), try converting those 4 kernels to `#[unsafe(naked)] extern "sysv64"` out-of-line functions first (matching AArch64's `aes{128,192,256}_block_asm` in `rind/src/low/aarch64/aes.rs:328-358`, avoiding Rust-ABI/stack overhead) within `AGENTS.md`'s 20% budget + enforce `#[inline(never)]`/naked across 100% of `RindIsa` `provenBlocks` in `admin/prove_lib/isa.py` and `admin/apple-bytes` (matching `admin/prove-bytes:897-903`) with a negative test; fall back to keeping `#[inline(always)]` + `#[used]` for those 4 kernels, documenting the inlined-copy scope gap explicitly in `proofs/docs/trust-base.md` (holding those rows at `?`), and enforcing `#[inline(never)]` on all other `provenBlocks` (explicit 4-entry allowlist + negative test) ONLY if naked `sysv64` still exceeds 20% on published `docs/benchmarks.md` rows (rejected: keeping `#[inline(always)]` + `#[used]` without trying naked `sysv64` first; building call-site inlined `#APP..#NO_APP` matcher machinery across callers; adding low-signal prose-terminology or duplicate license-checklist scripts).

### Completed slices

- VAES key setup and accessors are Aeneas-translated (`VaesKey.lean`, bound via `SysV` `CallDesc`).
- [PR #2514](https://github.com/kixel-ai/rind/pull/2514) landed plain integer Rust AES/CTR/CBC for x86_64 without SSSE3, retiring `AesNohwModel.lean` and `AesNohwCbcModel.lean`.
- [PR #2620](https://github.com/kixel-ai/rind/pull/2620) landed the PCLMULQDQ GHASH slice (`ghash::hash_blocks` and `ghash::key_powers` via `SysV` `CallDesc`).
- [PR #2946](https://github.com/kixel-ai/rind/pull/2946) landed Slice 4: assembly via `SysV` `CallDesc` for AES-NI key expansion, single blocks, and the CTR in `short` and `by8` (one Lean program at three widths, `AesCtr.lean`). Aeneas translates `counter_block`, `short` and `by8`, so `AesGcmModel.lean` no longer models them or `Counter`.

### Remaining work in this quest

1. **Post-Slice-4 cleanup ([#3038](https://github.com/kixel-ai/rind/issues/3038)):**
   - Drop `aes_ctr::apply_by8` and its unused 128-byte padded tail path: in `rind/src/low/x86_64/aes_gcm.rs`, have `by8` call `key.ctr8(nonce, ctr, chunks)` directly instead of `aes_ctr::apply_by8` (either via an inherent `pub(super) fn ctr8` on `HwKey`—updating `hw_ctr8_spec`'s generated function name and dropping both `rind_backend = "x86_64"` `cfg`s in `rind/src/low/generic/ctr.rs`—or via `impl Ctr8 for HwKey` while dropping the x86_64 `cfg` only from `generic::ctr::by8`); delete `apply_by8`, its `apply_by8_spec` tail proof in `proofs/Rind/X86_64/AesCtrBridge.lean`, and the superseded `by8_tails` test, switch `proofs/Rind/X86_64/AesGcmBy8.lean` from `apply_by8_spec` to `hw_ctr8_spec`, and update the `apply_by8` mention in `benchmarks/x86-aes-gcm-short.md`. Confirm paired x86_64 benchmarks stay within `AGENTS.md`'s 20% budget on the rows `docs/benchmarks.md` publishes against the commit before the cleanup, using `benchmarks/x86-aes-gcm-short.md` as a short-input diagnostic.
   - Switch `VaesKernel.tail` (`proofs/Rind/X86_64/AesGcmModel.lean`) to the translated `encrypt_block` proven by `hw_encrypt_block`, updating `proofs/Rind/X86_64/VaesCipher.lean` and untangling `proofs/Rind/X86_64/AesGcmAvx512.lean` (`foldlM_aesenc` and `aesEncrypt_rounds`, which still detour through `encrypt_eq` / `aes_gcm.encrypt` / `_mm_aesenc_si128` / `_mm_aesenclast_si128`), then delete `encrypt_eq` (`proofs/Rind/X86_64/AesGcmBy8.lean`), `aesenc_eq` and `aesenclast_eq` (`proofs/Rind/X86_64/AesKey.lean`), `low.x86_64.aes_gcm.encrypt` (`AesGcmModel.lean`), `_mm_aesenc_si128` and `_mm_aesenclast_si128` (`proofs/Rind/X86_64/Simd.lean`), and their two test cases in `admin/simd-vectors.rs`.
   - **Inlined-copy byte-check trust gap ([#3221](https://github.com/kixel-ai/rind/issues/3221) Note 1):** Convert `xor_ctr8` (`rind/src/low/x86_64/aes_ctr.rs`) and `aes{128,192,256}_encrypt` (`rind/src/low/x86_64/aes.rs`) from `#[inline(always)]` + `#[used]` statics to `#[unsafe(naked)] extern "sysv64"` out-of-line kernels (matching AArch64's `rind/src/low/aarch64/aes.rs:328-358`) and benchmark paired x86_64 rows (especially E-core 128 B seal and Zen 5 QUIC header mask); if within `AGENTS.md`'s 20% budget, remove the dummy `#[used]` statics and enforce `#[inline(never)]`/naked across 100% of `RindIsa` `provenBlocks` in `admin/prove_lib/isa.py:93-99`, `admin/prove_lib/asm.py:349-379`, and `admin/apple-bytes:184-185, 559-575` (matching `admin/prove-bytes:897-903`) with a negative test. Only if naked `sysv64` still exceeds 20% on published `docs/benchmarks.md` rows: retain `#[inline(always)]` + `#[used]` for those 4 kernels, document the inlined-copy scope gap explicitly in `proofs/docs/trust-base.md:14-20, 214-262` (holding those rows at `?`), and enforce `#[inline(never)]` on all other `provenBlocks` via an explicit 4-entry allowlist + negative test.
   - **Vale cutoff comments ([#3221](https://github.com/kixel-ai/rind/issues/3221) Note 2):** Mark the `VAES_AVX2_MINIMUM_CIPHER_LEN` and `AVX_VALE_SEAL_FROM` comments (`rind/src/low/x86_64/aes_gcm.rs:609-632`) and `ALGORITHMS.md:1645-1671` as predating [PR #2946](https://github.com/kixel-ai/rind/pull/2946)'s AES-NI assembly (optionally spot-check VAES-AVX2 short seals on Arrow Lake / Zen 3 during `#3038`'s benchmark pass; no pre-VAES Coffee Lake sweep).
   - **Stale `"intrinsics"` docs ([#3221](https://github.com/kixel-ai/rind/issues/3221) Note 4 + [#3038](https://github.com/kixel-ai/rind/issues/3038#issuecomment-8207703168) leftovers):** Refresh stale `"intrinsics"` wording in `ALGORITHMS.md:1620, 1687-1688`, `rind/src/low/x86_64/cpu.rs:478`, `.github/workflows/ctgrind.yml:145, 152`, and `sh/cpu-tiers.sh:44`; and update `quest/m4/aeneas-fn-pointers.md:42` (if still present when executing).
2. **Verify:**
   - Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on x86_64 tiers to confirm published `docs/benchmarks.md` rows stay within `AGENTS.md`'s 20% budget, and pass `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Closes

- [#3038](https://github.com/kixel-ai/rind/issues/3038)
- [#3221](https://github.com/kixel-ai/rind/issues/3221)

## Related

- [Replace x86_64 AVX-512 AES-GCM, VAES wrappers, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) - parallel sibling owning AVX-512 kernels, `aes_gcm_vaes.rs` wrappers, and `GhashModel.lean`
- [Replace x86_64 SSSE3/bitsliced composed AES-GCM loop](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md) - parallel sibling owning the `composed` loop in `AesGcmModel.lean`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Prove x86_64 AES-CBC and CTR in Lean](/quest/m2/verified/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - owns these theorems' open assumptions
