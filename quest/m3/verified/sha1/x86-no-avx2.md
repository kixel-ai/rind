# [L] SHA-1 is proven on x86_64 without AVX2

## Goal

aws-lc's `sha1_block_data_order_avx` (Intel), `_ssse3` (elsewhere), and `_nohw` (without SSSE3) are proven against FIPS 180-4, discharging `Sha1Routine`'s `Avx`, `Ssse3`, and `Nohw` cases and retiring the last of x86_64's SHA-1 hypothesis.

## Plan

- Route (aligned to the 2026-11-18 Lean ruling): Lean assembly proofs on pyca/verified-garbage's vendored x86_64 model against `Rind/HashSpec.lean`, with their leakage contracts stated.
- Do this together with [sha2-x86-no-avx2](/quest/m3/verified/sha2-x86-no-avx2.md), which proves the same tiers' SHA-2 routines on the same model: share its wrapper bindings and model setup.

## Required

- [SHA-1 on aarch64 without the crypto extension](/quest/m3/verified/sha1/aarch64-nohw.md) - lands first, per the decided order

## Related

- [x86_64 SHA-2 without AVX2](/quest/m3/verified/sha2-x86-no-avx2.md) - same tiers and model
