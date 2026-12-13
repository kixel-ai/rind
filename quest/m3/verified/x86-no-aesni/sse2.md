# [XL] Prove x86_64's SSE2 bitsliced AES and integer GHASH

## Goal

Prove the [AES APIs](/quest/m3/verified/x86-no-aesni/README.md) end to end
for `cpu = ["!ssse3"]`. This predicate alone excludes `HaveAesHardware`.
Land the tier's strict ✓ with its proofs.

## Plan

- Translate the x86_64 configuration of `low/generic/aes_nohw.rs` through
  `admin/prove`'s Aeneas symmetric pass. Model and CPU-test `_mm_srli_si128`,
  `_mm_srli_epi32`, `_mm_slli_epi32` and `_mm_set_epi32` in `Simd.lean` and
  `admin/simd-vectors.rs`. Where translation stops, use checked Rust
  quotations for the mask transmute, unaligned block loads and stores and
  zipped or chunked loops, or translate equivalent Rust that
  preserves performance. Reuse `Rind.Core`'s models of `as_flattened_mut`,
  `as_flattened`, `as_chunks_mut`, `as_chunks` and `split_last`. For reverse
  iteration over a shared slice, follow `X86_64/FrostGroup.horner_loop_spec`.
- Prove the 128-bit layout (eight blocks), transpose, key expansion and
  per-call bitslicing, rounds, block encryption and wrapping CTR against
  FIPS 197 and the mode specs. Reuse the bit circuits and loop arguments
  from `Armv7/AesNohw*` where applicable. Its 32-bit proof covers neither
  the inverse S-box, inverse row shifts and column mixing, reverse round
  order and block decryption, nor CBC chaining in either direction.
- Translate `low/generic/ghash_nohw.rs`. For `gcm_mul64_wide`, prove that
  each spaced product's base-16 coefficients are at most 15 after clearing
  the low nibble. Recover parity, add the four masked contributions through
  the x86_64 `low.ct.opaque_u64` identity, and reuse the reduction and fold from
  `Armv7/GhashNohw`. Its bit-blasted 32-bit multiplier is a different path.
- Replace the opaque `Ghash::add_by` and `aes_gcm::composed` boundaries in
  `admin/prove` and `AesGcmModel` with translations or quote-checked models.
  Prove padding, ciphertext hashing before decryption and after encryption,
  groups of up to 24 × 128 bytes, wrapping counters and the final remainder.
  Cover `add_lengths` via `None => self.add` as well as CLMUL, including
  `AesGcmAny`'s initial counter and tagged operation and `GcmKey`.
- Put target-specific key predicates, dispatch and block contracts in each
  target's `AesKey` alongside the existing low mode proofs. Generalize the
  hardware-only assumptions in `AesCipher`, `AesModesApi` and `AesKw` and
  preserve the shared HKDF and HPKE proofs. Build the generated aarch64
  copies too, including `HkdfAead`'s rewritten import, and preserve Armv7's
  generated `AesGcmApi` and `GcmKey`. Check each target's `Axioms.lean`.

## Waiting

- Maintainer: How should CBC and composed GCM call AES across the proof
  modules? [The translation failures](/UPSTREAM.md#aeneas-cannot-translate-several-kinds-of-rust)
  leave both loops opaque. Their quote-checked models would need to call
  the schedule and CTR functions from the translation that imports those
  models, creating an import cycle.
  - Extract AES and CTR separately (Recommended) - Put those functions below the symmetric pass, as for integer GHASH. Model only the blocked loops and keep the Rust unchanged.
  - Rewrite the Rust loops - Use indexing and split slices to avoid the failing iterator translations. Keep the change only if benchmarks show no regression at any size.
