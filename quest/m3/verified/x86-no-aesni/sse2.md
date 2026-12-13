# [XL] Prove x86_64's SSE2 bitsliced AES and integer GHASH

## Goal

Prove the [AES APIs](/quest/m3/verified/x86-no-aesni/README.md) end to end
for `cpu = ["!ssse3"]`. This predicate alone excludes `HaveAesHardware`.
Land the tier's strict ✓ with its proofs.

## Plan

Decided 2026-12-13 (maintainer, /quest-run after /quest-advice): ✅ rewrite
the CBC and composed GCM loops to translate directly, keeping each rewrite
only if it has no measured regression at any size. Compare both CBC
directions on SSE2, Armv7 without NEON and portable, and GCM on SSE2 and
SSSE3, against the original and aws-lc-rs. Extract a leaf and quote-check
a model only for a function that regresses. Rejected splitting AES and CTR
out of the symmetric pass for all three loops or modifying Aeneas semantics.

[Measurements](https://github.com/kixel-ai/rind/pull/1911) ruled out each
rewrite independently. SSE2 CBC encryption slowed at several sizes,
decryption at 15 bytes and GCM on both SSE2 and SSSE3. Keep the original
loops under source-checked quotations, with the translated AES and CTR
leaves in the existing x86_64 base pass alongside integer GHASH. The
symmetric pass translates the callers and checks the shared declarations.

The SSE2 proofs cover the compact key expansions at all three sizes,
per-call bitslicing, the forward and inverse ciphers, CBC and wrapping
CTR. The CTR proof also builds for Armv7's two-block batch. `RunsAes`
covers the hardware and SSE2 dispatch paths through block encryption,
QUIC header protection, HKDF-derived header keys, CBC, CTR and KW/KWP.
The composed GCM proof covers grouping, counter wrap, padding, ciphertext
hashing and the tag from any initial counter, given a correct compact
schedule and a whole-block GHASH callback.

- Prove the translated `low/generic/ghash_nohw.rs`. For `gcm_mul64_wide`,
  show that each spaced product's base-16 coefficients are at most 15
  after clearing the low nibble. Recover parity, add the four masked
  contributions through the x86_64 `low.ct.opaque_u64` identity, and reuse
  the reduction and fold from `Armv7/GhashNohw`. Its bit-blasted 32-bit
  multiplier is a different path.
- Discharge `HashesBlocks` in `AesGcmComposed.lean`’s `nohw_tagged_from` with the
  integer table. Extend GCM setup, dispatch and the exported APIs to
  SSE2, including `AesGcmAny`'s initial counter, `GcmKey`, HKDF and HPKE.
  Preserve the hardware kernels' stronger round-key facts.
- Build the generated aarch64 copies and Armv7's `AesGcmApi` and `GcmKey`.
  Check each target's `Axioms.lean`, keep the four new intrinsic models
  covered by the CPU vectors and update the measured verification rows.
