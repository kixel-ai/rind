# [XL] Prove the portable backend's AES and one-shot AES-GCM

## Goal

Prove AES and one-shot AES-GCM through the portable backend's exported APIs
on both 32-bit and 64-bit targets. The [SSE2 proof](https://github.com/kixel-ai/rind/pull/1911)
and armv7 proofs cover shared routines on their targets. Neither covers
the portable backend's key types, dispatch or mode glue.

## Plan

Decided 2026-12-14 (afk, /quest-afk): let armv7 own the shared 32-bit inverse
cipher and mode proofs so both targets can use one argument. Prove
[incremental sealing](/quest/m3/verified/gcm-sealer.md) separately across
backends because it carries counter and GHASH state between calls.

- Extend `admin/prove`'s existing `Portable` (64-bit) and `Mcu` (32-bit)
  Aeneas translations, removing the generated MCU dispatch's rejection of
  AES keys. Instantiate armv7's 32-bit bitslice and mode proofs on `Mcu`.
  Prove the 64-bit word operations and layout, reusing the shared round
  arguments from armv7 and SSE2.
- Reuse armv7's `PartsFor` and the AES API proofs in both translations,
  with the integer GHASH fold over each width's word product. Prove key
  setup, both block directions, CBC, CTR, key wrap, QUIC masks and one-shot
  GCM including custom IVs, truncated tags and failed opens.
- For 32-bit buffer growth keep the generic contract assuming successful
  `Extend`. For concrete `Vec<u8>` appends use the MCU
  [growth bound](/proofs/Rind/Mcu/ChaCha20Poly1305Api.lean#L225) of at most
  `2^30` bytes after extension so even doubling the old capacity fits
  `isize::MAX`. The x86_64 proofs' `Usize.max` bound alone is insufficient.
- Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
  to both translations. Pin each API theorem's axioms and update the proof
  ledger and coverage for measured operations.

## Required

- [armv7 AES modes](/quest/m3/verified-armv7/aes-modes-cells.md) - supplies the 32-bit inverse cipher, CTR and CBC proofs for the portable tier
