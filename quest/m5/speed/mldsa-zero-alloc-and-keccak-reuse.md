# [L] Zero-alloc ML-DSA sign/verify and persistent interleaved 8-way Keccak

## Goal

Eliminate per-call heap allocations in ML-DSA signing and uncached verification, saturate all 8 Keccak lanes in ML-DSA-44 `ExpandMask`, and keep 8-way Keccak states interleaved across consecutive squeezes in pure, Aeneas-translated Rust over the existing proven Keccak assembly:

- Keep 8-way AVX-512 / AVX2 Keccak states in persistent interleaved `[[u64; 8]; 25]` layout inside `Shake128x8` / `Shake256x8` across multi-block squeezes (using the existing proven `interleave`, `permute8`, and `deinterleave` assembly in `low/x86_64/sha3_keccak_lanes`, avoiding full-state interleave+deinterleave round-trips on every squeeze across ML-DSA and ML-KEM).
- Row-stream `A * z` during uncached ML-DSA `verify` (`rind/src/mid/mldsa.rs`) using only `O(L)` stack polynomials (~4–7 KiB) instead of heap-allocating the entire `K * L` matrix `A` (16–56 KiB, exceeding L1d).
- Shrink ML-DSA `sign` scratch by storing `w1`'s 4–6 bit coefficients in `u8` (reducing scratch from 16–30 KiB to ~13–24 KiB across ML-DSA-44/65/87) and allocate it on the stack (eliminating per-sign heap allocation and heap zeroing, verified for `opt-level = 0` debug stack safety).
- Batch two consecutive rejection attempts (`2 * L = 8` polynomials) or saturate all 8 lanes in ML-DSA-44 `ExpandMask` instead of leaving 4 of 8 AVX-512 Keccak lanes idle.

Non-goals: writing new AVX-512 or AArch64 ML-DSA NTT/pointwise/reduce assembly, reintroducing Rust SIMD intrinsics or `Simd.lean` hand models, or changing ML-DSA's public API or cached `ReuseCache` behavior.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Land only pure-Rust zero-alloc ML-DSA streaming, 8-way `ExpandMask` saturation, and persistent interleaved 8-way Keccak reuse over existing proven assembly (rejected: adding new ungrounded AVX-512/AArch64 ML-DSA NTT/pointwise assembly, which would grow ungrounded x86_64 EVEX ISA at `?` until Kraken covers EVEX; dropping ML-DSA perf work).
- ✅ Shrink ML-DSA `sign` scratch (`u8` `w1` -> ~13–24 KiB) and move it to the stack with an `opt-level = 0` debug-stack check (rejected: keeping `sign` scratch on the heap).

Implementation steps:

1. **Persistent interleaved 8-way Keccak (`low/x86_64/sha3_keccak8_f1600.rs` & `mid/sha3`):**
   - Today `sha3_keccak_nof8_f1600` interleaves, runs `permute8`, and deinterleaves all 1,600 bytes on every single squeeze (5 full transposes per 8-polynomial batch in ML-DSA `expand_a`, plus `expand_s` and `expand_mask`).
   - Store the 8-way sponge state in interleaved layout (`Lanes<25>` / `[[u64; 8]; 25]`) on AVX-512 (and 4-way interleaved on AVX2 where applicable) during `Shake128x8` / `Shake256x8`: absorb seeds directly into interleaved lanes once, call `permute8` in place on each squeeze, and deinterleave only the output rate words needed per squeeze. Reuse the existing proven assembly blocks without adding any new assembly instructions or ISA forms.
2. **Row-streamed zero-alloc uncached ML-DSA `verify` (`rind/src/mid/mldsa.rs`):**
   - In `verify_internal`'s uncached arm (when `ReuseCache` does not retain `A`), eliminate `let mut a = alloc::vec![Poly::ZERO; kl]` (16–56 KiB). Expand `A` row by row (or 8-polynomial window across adjacent rows, bounded by stack buffer of at most 8 `Poly`s = 8 KiB), immediately accumulating `mldsa_pointwise_acc` into `w_approx[i]`, applying `use_hint` / `pack_w1`, and discarding each row before expanding the next.
   - Keep cached verification (`ReuseCache`) unchanged when the key is reused.
3. **Shrunk stack-allocated ML-DSA `sign` scratch & ML-DSA-44 8-lane `ExpandMask`:**
   - Represent `w1` as `[[u8; N]; K]` (4–6 bit coefficients fit in `u8`: 1–2 KiB instead of 4–8 KiB) for `decompose`, `pack_w1`, and `pack_hints`, shrinking total `sign` scratch from 16/22/30 KiB down to ~13/17.5/24 KiB for ML-DSA-44/65/87, and place `scratch` on the stack. Leave stack scratch unwiped per `AGENTS.md` (which requires wiping keyed state and private-key-derived heap scratch before freeing, and explicitly forbids wiping stack temporaries).
   - Verify `opt-level = 0` debug stack frame size on x86_64, aarch64, and Windows (no redundant by-value stack copies like those tracked in [mlkem-debug-stack](/quest/m4/mlkem-debug-stack.md)).
   - In `expand_mask` for ML-DSA-44 (`L = 4`), check whether prefetching/generating two attempts' masks in one 8-lane `Shake256x8` squeeze (8 polynomials, since FIPS 204 ML-DSA-44 averages ~4.25 attempts!) reduces Keccak work cleanly without wasting work on rare 1-attempt signs; keep the simpler/faster schedule backed by paired `swole` measurements.
4. **Proofs and verification:**
   - Update ML-DSA and Keccak Lean proofs over Aeneas translations (`admin/prove lean --changed`, keeping zero hand models and preserving every `verified.toml` mark).
   - Run `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-binsec`, `rind-tests/tests/zeroing.rs`, ML-DSA Wycheproof/FIPS 204 KATs, paired `swole` benchmarks (`mldsa`, `mlkem`, `sha3`), and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Defer ML-KEM-512/1024 A^T decoding with stack streaming and lazy ReuseCache](/quest/m5/speed/mlkem-512-1024-lazy-decode.md) - also benefits from persistent interleaved 8-way Keccak
- [Replace x86_64 and aarch64 parallel SHA-256, multi-way Keccak, 8x ML-KEM sampler, and SHA-1 intrinsics with assembly](/quest/m1/foundations/simd-to-asm/parallel-hash-and-mlkem.md) - owns the underlying multi-way Keccak assembly blocks
- [Reduce ML-KEM debug stack usage in encaps_mitigated and mlkem768_vg](/quest/m4/mlkem-debug-stack.md) - reference for `opt-level = 0` debug-stack hygiene
