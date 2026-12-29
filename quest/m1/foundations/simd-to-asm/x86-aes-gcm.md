# [M] Replace x86_64 AES-NI CTR/block intrinsics with assembly and clean up apply_by8

## Goal

Finish Slice 4 (in-flight in [PR #2946](https://github.com/kixel-ai/rind/pull/2946)) and its post-Slice-4 cleanup ([#3038](https://github.com/kixel-ai/rind/issues/3038)) for `rind/src/low/x86_64/{aes,aes_gcm}.rs`: replace the AES-NI key expansion, single-block, and `short`/`by8` CTR intrinsics with assembly bound via `SysV` `CallDesc` and `#check_spec_boundary` satisfiability witnesses, retire `AesGcmModel.lean`'s `counter_block`/`Counter`/`short`/`by8`/`encrypt` definitions and `_mm_aesenc*` from `Simd.lean`, and drop `aes_ctr::apply_by8` and its unused 128-byte padded tail path within `AGENTS.md`'s 20% threshold.

Non-goals: AVX-512 AES-GCM/GHASH kernels, `aes_gcm_vaes.rs` wrappers, and `GhashModel.lean`/`VgAesGcmModel.lean` retirement (split into [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md)), the SSSE3/bitsliced `composed` loop (split into [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md)), or retiring `VaesInitBinding.lean` (owned by [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ prefer audited upstream assembly (`Vale`, `aws-lc`, `s2n-bignum`) within the speed budget, write minimal new `global_asm!` / `.s` routines only for gaps, and land in parallel with `x86-kraken-isa-refinement` (rejected: keeping Rust intrinsics with SymCrypt axioms; Lean-generator-only emission; gating on ISA grounding first).

Decided 2026-12-22 (maintainer, [PR #2514](https://github.com/kixel-ai/rind/pull/2514#issuecomment-7960896265)): ✅ plain Rust is the final form of AES on x86_64 without SSSE3, with constant time checked by `admin/ctgrind` on the release build, as for the portable backend (rejected: assembly with a leakage proof for this tier as later work).

Decided 2026-12-23 (maintainer, [PR #2601](https://github.com/kixel-ai/rind/pull/2601)): ✅ the speed budget is `AGENTS.md`'s, under 20% on the rows [docs/benchmarks.md](/docs/benchmarks.md) publishes, since formal verification comes first (replaces the 3% above).

Split on 2026-12-28 (`/quest-plan` parallel-unblocking audit): AVX-512 AES-GCM/GHASH + `aes_gcm_vaes.rs` wrappers live in [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) and the SSSE3/bitsliced `composed` loop lives in [x86-aes-gcm-composed](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md). Whichever of the three `x86-aes-gcm*` siblings lands last deletes `proofs/Rind/X86_64/AesGcmModel.lean` from `admin/lean_foundations.py` once no definitions remain in it.

### Completed slices

- VAES key setup and accessors are Aeneas-translated (`VaesKey.lean`; `VaesInitBinding.lean` retires in [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).
- [PR #2514](https://github.com/kixel-ai/rind/pull/2514) landed plain integer Rust AES/CTR/CBC for x86_64 without SSSE3, retiring `AesNohwModel.lean` and `AesNohwCbcModel.lean`.
- [PR #2620](https://github.com/kixel-ai/rind/pull/2620) landed the PCLMULQDQ GHASH slice (`ghash::hash_blocks` and `ghash::key_powers` via `SysV` `CallDesc`).

### Remaining work in this quest

1. **Slice 4 — AES-NI key expansion, single-block, and `short`/`by8` CTR ([PR #2946](https://github.com/kixel-ai/rind/pull/2946)):**
   - Replace the AES-NI key expansion, single-block, and `short`/`by8` CTR intrinsics in `rind/src/low/x86_64/{aes,aes_gcm}.rs` with assembly bound via `SysV` `CallDesc` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)) with `#check_spec_boundary` entry and output satisfiability witnesses ([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)), proving functional correctness (against Vale's FIPS 197 and `Rind.GhashSpec`) and leakage contracts in Lean, wiring `admin/prove bytes`, `admin/apple-bytes`, `admin/ctgrind`, `admin/ct-sde`, and `admin/ct-vartime`.
   - Retire `AesGcmModel.lean`'s `counter_block`, `Counter`, `short`, `shortCtr`, `by8`, and `by8_loop` definitions (deleting `AesGcmModel.lean` whole only if both siblings have already retired its remaining definitions).
2. **Post-Slice-4 cleanup ([#3038](https://github.com/kixel-ai/rind/issues/3038)):**
   - Drop `aes_ctr::apply_by8` and its unused 128-byte padded tail path: in `rind/src/low/x86_64/aes_gcm.rs`, have `by8` call `key.ctr8(nonce, ctr, chunks)` directly instead of `aes_ctr::apply_by8` (either via an inherent `pub(super) fn ctr8` on `HwKey`—updating `hw_ctr8_spec`'s generated function name and dropping both `rind_backend = "x86_64"` `cfg`s in `rind/src/low/generic/ctr.rs`—or via `impl Ctr8 for HwKey` while dropping the x86_64 `cfg` only from `generic::ctr::by8`); delete `apply_by8`, its `apply_by8_spec` tail proof in `proofs/Rind/X86_64/AesCtrBridge.lean`, and the superseded `by8_tails` test, switch `proofs/Rind/X86_64/AesGcmBy8.lean` from `apply_by8_spec` to `hw_ctr8_spec`, and update the `apply_by8` mention in `benchmarks/x86-aes-gcm-short.md`. Confirm paired x86_64 benchmarks stay within `AGENTS.md`'s 20% budget on the rows `docs/benchmarks.md` publishes against the commit before the cleanup, using `benchmarks/x86-aes-gcm-short.md` as a short-input diagnostic.
   - Switch `VaesKernel.tail` (`proofs/Rind/X86_64/AesGcmModel.lean`) and `VgKey.make` (`proofs/Rind/X86_64/Aes/FunsExternal.lean`, if not already removed by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)) to the translated `encrypt_block` proven by `hw_encrypt_block`, updating downstream proofs (`proofs/Rind/X86_64/VaesCipher.lean`, `proofs/Rind/X86_64/VgAesGcm.lean`, `proofs/Rind/X86_64/VgAesGcmModel.lean`) and untangling `proofs/Rind/X86_64/AesGcmAvx512.lean` (`foldlM_aesenc` and `aesEncrypt_rounds`, which still detour through `encrypt_eq` / `aes_gcm.encrypt` / `_mm_aesenc_si128` / `_mm_aesenclast_si128`), then delete `encrypt_eq` (`proofs/Rind/X86_64/AesGcmBy8.lean`), `aesenc_eq` and `aesenclast_eq` (`proofs/Rind/X86_64/AesKey.lean`), `low.x86_64.aes_gcm.encrypt` (`AesGcmModel.lean`), `_mm_aesenc_si128` and `_mm_aesenclast_si128` (`proofs/Rind/X86_64/Simd.lean`), and their two test cases in `admin/simd-vectors.rs`.
3. **Verify:**
   - Run paired `swole` benchmarks across AES-GCM, AES-CTR, AES-CBC, and QUIC header protection on x86_64 tiers to confirm published `docs/benchmarks.md` rows stay within `AGENTS.md`'s 20% budget, and pass `just prove lean --changed`, `admin/ledger check`, and `just ci`.

## Closes

- [#3038](https://github.com/kixel-ai/rind/issues/3038)

## Related

- [Replace x86_64 AVX-512 AES-GCM, VAES wrappers, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) - parallel sibling owning AVX-512 kernels, `aes_gcm_vaes.rs` wrappers, and `GhashModel.lean`
- [Replace x86_64 SSSE3/bitsliced composed AES-GCM loop](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-composed.md) - parallel sibling owning the `composed` loop in `AesGcmModel.lean`
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - grounds the x86_64 Lean ISA semantics for `✓`
- [Prove x86_64 AES-CBC and CTR in Lean](/quest/m2/verified/x86-aes.md) - coordinates x86_64 AES Lean ISA coverage
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces `VaesInitBinding.lean` and supplies `SysV` `CallDesc` for remaining slices
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry and output satisfiability witnesses
- [Discharge open assumptions on x86_64 AES-GCM theorems](/quest/m1/foundations/discharge-tls13-assumptions/aead.md) - coordinates `LazyVgKey` isolation
