# [L] Prove the portable backend's key wrap and register its AES proofs

## Goal

Prove AES key wrap through the portable backend's exported API on both 32-bit
and 64-bit targets, and publish the backend's AES proofs in
`benchmarks/verified.toml`. The `Portable` and `Mcu` translations already
prove `cipher`'s AES keys, block, CTR and CBC APIs, one-shot AES-GCM, and AES
QUIC header protection, as [AES](/proofs/docs/aes.md) describes.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`): ✅ build on the shared `u32`
lane proofs on both widths. Prove
[incremental sealing](/quest/m3/verified/gcm-sealer.md) separately across
backends because it carries counter and GHASH state between calls.

- **Key wrap**: `mid/aes_kw.rs` goes through `u64::{from_ne_bytes,to_ne_bytes,to_be}`,
  whose only model, `Rind/CoreLittleEndian.lean`, is
  [barred from these translations](/proofs/docs/spec-tests.md) because the
  portable backend also runs on big-endian targets. First write the register
  as explicit big-endian bytes within the 3% speed budget, or model the
  conversions for both byte orders. Then add `mid::aes_kw` to `admin/prove`'s
  `portable_cipher`, `key_wrap` to its portable `Symmetric` family, and copy
  `Rind/X86_64/AesKw.lean`. The inverse block cipher it needs is
  `Rind/Portable/AesSchedule.lean`'s.
- For concrete `Vec<u8>` appends on the MCU, bound the final length by `2^30`
  bytes, as `admin/prove` does for `aes_gcm_seal_append_tag_vec`, so even
  doubling the old capacity fits `isize::MAX`.
- **Marks**: register the measured portable operations in
  `benchmarks/verified.toml`: CTR, CBC, AES-GCM and header protection now, and
  key wrap once proven. New theorem roots need a full `admin/prove lean`.
  Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
  to both translations, and pin each API theorem's axioms.
