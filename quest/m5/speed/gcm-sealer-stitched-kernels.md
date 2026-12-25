# [M] Route GcmSealer through the existing stitched VAES and AArch64 PMULL kernels

## Goal

Wire incremental AES-GCM (`rind/src/mid/gcm_sealer.rs::crypt_blocks`) on x86_64 VAES (`aes_gcm_enc_update_vaes_avx{2,512}`) and AArch64 PMULL (`s2n-bignum` `aes128/256_gcm_enc[_alt]` and `aes192_gcm_enc`) directly to the already-proven stitched streaming update kernels instead of running separate `key.ctr` + `key.ghash` passes (closing the 1.69× streaming-vs-one-shot gap noted in `ALGORITHMS.md` on Xeon 6973P-C with zero new assembly or proof foundations), while keeping all Aeneas and Lean proofs (`GcmState.lean`, `GcmSealer.lean`, `VaesUpdate.lean`, AArch64 Sail/HOL-Light) intact.

Non-goals: adding new assembly routines, changing `aead::Sealer`'s public API, adding out-of-place `seal_copy` for `rind-rustls` 0.23 (out-of-place TLS sealing rides on `rustls` 0.24 in [rind-rustls-0.24](/quest/m4/rind-rustls-0.24.md)), or re-stitching non-VAES x86_64 `by8` (intentionally two-pass after PR #2620).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ reuse the existing in-tree proven stitched streaming AES-GCM kernels (`aes_gcm_enc_update_vaes_avx{2,512}` on x86_64 VAES and `stitched::<true>` on AArch64 PMULL) inside `GcmSealer` without adding new assembly or changing `rind-rustls` 0.23 (rejected: dropping `GcmSealer` stitching; duplicating out-of-place TLS sealing work already tracked in `rind-rustls-0.24`).

Implementation steps:

1. **Add a single stitched whole-block method on `low::AesGcm`:**
   - Add `pub(crate) fn encrypt_and_ghash_blocks(&self, nonce: &[u8; 12], counter: u32, xi: &mut [u8; 16], blocks: &mut [[u8; 16]])` on `AesGcm` across all backends.
   - **x86_64 (`rind/src/low/x86_64/aes_gcm.rs`, `aes_gcm_vaes.rs`):** when the key holds `GhashTable::Avx512` (respecting `zen5` width choice) or `GhashTable::VaesAvx2` and `blocks` meets the VAES crossover threshold, call the existing proven `update_enc_avx512` / `update_enc_avx2` directly on the whole `blocks` slice (passing `State([counter_block(nonce, counter), *xi])`, updating `*xi = state.0[1]`, and skipping `CHUNK_BLOCKS` 4 KiB L1 chunking because CTR and GHASH are fused in registers). Verify total message/slice length bounds match [vaes-update-length-bound](/quest/m1/foundations/vaes-update-length-bound.md) (`bulk.length < 2^63`, already guaranteed by `GcmSealer`'s `2^36 - 32` plaintext limit). Fall back to the existing `CHUNK_BLOCKS` chunked `ctr + ghash` loop for non-VAES tiers (`by8`, `composed`) and short updates below crossover.
   - **AArch64 (`rind/src/low/aarch64/aes_gcm.rs`):** when the key holds `HwKey` + `PmullTable` (and `eight_way` for AES-192), call the existing proven `stitched::<true>(hw_key, table, xi, &mut ctr_block, blocks)` directly over the whole `blocks` slice (preserving the `in_low_half` check for `_alt` kernels); fall back to chunked `ctr + ghash` on NEON/no-crypto tiers.
   - **ARMv7 and portable (`low/arm/`, `low/portable/`):** keep the existing chunked `ctr + ghash` implementation behind `encrypt_and_ghash_blocks`.
2. **Update `mid/gcm_sealer.rs` and Lean proofs:**
   - Update `crypt_blocks` in `rind/src/mid/gcm_sealer.rs` to call `key.encrypt_and_ghash_blocks(nonce, counter, xi, blocks.as_chunks_mut().0)` (staying 100% Aeneas-translatable as in PR #2390).
   - Compose the existing VAES `VaesUpdate` / `AesGcmVaes` and AArch64 `stitched` functional theorems into `GcmState.lean` and `GcmSealer.lean` so `aead::Sealer` proofs remain complete for arbitrary update partitions with zero new axioms or hand models.
3. **Verification:**
   - Run `admin/prove lean --changed`, `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-binsec`, `rind-tests` AES-GCM sealer partition/Wycheproof/differential tests, paired `swole` benchmarks (`aead_sealer` on `azure-x64`, `azure-arm`, `mini`, `desktop`), and `just ci`.
   - Update `ALGORITHMS.md`'s `GcmSealer` note once the streaming gap closes.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Tighten VaesUpdate.lean axiom length bounds to match proved theorems](/quest/m1/foundations/vaes-update-length-bound.md) - aligns VAES update slice length bounds (`< 2^63`)
- [Replace x86_64 Rust AES, AES-GCM, and GHASH intrinsics with assembly](/quest/m1/foundations/simd-to-asm/x86-aes-gcm.md) - touches x86_64 AES-GCM wrappers and proofs
- [Publish the incremental AES-GCM proofs on armv7 and portable](/quest/m3/verified/gcm-sealer.md) - publishes armv7/portable sealer proof marks
- [rind-rustls supports rustls 0.24](/quest/m4/rind-rustls-0.24.md) - owns out-of-place TLS record sealing once `rustls` 0.24 ships
