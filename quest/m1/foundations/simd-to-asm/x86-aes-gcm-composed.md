# [M] Replace x86_64 SSSE3/bitsliced composed AES-GCM loop

## Goal

Retire the `composed` loop hand-model (`composed`, `composed_run`, `composed_groups`) in `proofs/Rind/X86_64/AesGcmModel.lean` (the loop in `rind/src/low/x86_64/aes_gcm.rs` that interleaves CTR and GHASH on the SSSE3 and bitsliced tiers, currently blocked on mutable chunk iteration and intrinsics) so Aeneas translates the SSSE3/bitsliced AES-GCM path directly—deleting `AesGcmModel.lean` whole once all three `x86-aes-gcm*` siblings ([x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md), [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md), and this quest) have landed—while keeping published `docs/benchmarks.md` rows within `AGENTS.md`'s 20% threshold.

Non-goals: AES-NI CTR/block Slice 4 and `#3038` cleanup (owned by [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md)) or AVX-512 AES-GCM/GHASH and `aes_gcm_vaes.rs` wrapper models (owned by [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md)).

## Plan

Split from [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so the SSSE3/bitsliced `composed` loop retires in parallel with [PR #2946](https://github.com/kixel-ai/rind/pull/2946) and [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md).

- Refactor `composed` in `rind/src/low/x86_64/aes_gcm.rs` (eliminating `chunks_exact_mut` / mutable chunk iteration and any remaining intrinsics over aligned `[u8; 16]` slices, or calling the proven CTR/GHASH blocks cleanly) so Aeneas translates the SSSE3 and bitsliced AES-GCM loops directly.
- Prove functional correctness over the Aeneas translation against Vale's FIPS 197 / `Rind.GhashSpec`, and delete the `composed` hand-model definitions/quotes from `proofs/Rind/X86_64/AesGcmModel.lean` (deleting `AesGcmModel.lean` whole from `admin/lean_foundations.py` only if both [x86-aes-gcm](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) and [x86-aes-gcm-avx512](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) have already retired the remaining definitions).
- Drop unused `Rind/Lanes.lean` helpers (`lane16`, `ofLanes16`) if still present.
- Run paired `swole` benchmarks on SSSE3/non-AES-NI x86_64 tiers to confirm published rows stay within `AGENTS.md`'s 20% threshold, and verify with `just prove lean --changed`, `admin/ledger check`, `admin/ctgrind`, and `just ci`.

## Hosts

- linux - Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace x86_64 AES-NI CTR/block intrinsics with assembly and clean up apply_by8](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - parallel AES-NI Slice 4 sibling
- [Replace x86_64 AVX-512 AES-GCM, VAES wrappers, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm-avx512.md) - parallel AVX-512 and VAES wrapper sibling
- [Retire Rust SIMD intrinsic models and enforce asm-only low SIMD](/quest/m1/foundations/simd-to-asm/README.md) - closing cleanup deleting `Simd.lean` once all children merge
