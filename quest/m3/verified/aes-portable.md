# [XL] Prove the portable backend's AES and one-shot AES-GCM

## Goal

Prove AES and one-shot AES-GCM through the portable backend's exported APIs
on both 32-bit and 64-bit targets, building on the shared bitsliced lane
proofs in [aes-nohw-lanes](/quest/m3/verified/aes-nohw-lanes.md) to cover
the portable backend's key types, dispatch, key wrap, QUIC header protection,
and one-shot GCM.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`; supersedes the 2026-12-14
AFK decision to wait on armv7's 32-bit `aes_nohw.c` inverse cipher): ✅
build on [aes-nohw-lanes](/quest/m3/verified/aes-nohw-lanes.md)'s shared
`u32` lane proofs on both 32-bit and 64-bit targets, dropping the old 64-bit
word proofs and armv7 inverse-cipher dependency. Prove
[incremental sealing](/quest/m3/verified/gcm-sealer.md) separately across
backends because it carries counter and GHASH state between calls.

- Extend `admin/prove`'s `Portable` (64-bit) and `Mcu` (32-bit) Aeneas
  translations to the exported AES and AES-GCM APIs, removing the generated
  MCU dispatch's rejection of AES keys, and compose over `aes-nohw-lanes`'s
  key setup, block, CTR, and CBC proofs on both widths.
- Reuse armv7's `PartsFor` (`Rind/Armv7/AesGcm.lean`) and the AES API proof
  pattern (`Rind/X86_64/AesModesApi.lean`) in both translations, with the
  integer GHASH fold over each width's word product. Prove key types,
  dispatch, key wrap, QUIC masks, and one-shot GCM including custom IVs,
  truncated tags, and failed opens.
- For 32-bit buffer growth keep the generic contract assuming successful
  `Extend`. For concrete `Vec<u8>` appends use the MCU
  [growth bound](/proofs/Rind/Mcu/ChaCha20Poly1305Api.lean#L225) of at most
  `2^30` bytes after extension so even doubling the old capacity fits
  `isize::MAX`. The x86_64 proofs' `Usize.max` bound alone is insufficient.
- Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
  to both translations. Pin each API theorem's axioms and update the proof
  ledger and coverage for measured operations.

## Required

- [Share the bitsliced AES lane implementation and proofs across portable and armv7](/quest/m3/verified/aes-nohw-lanes.md) - supplies the 32-bit and 64-bit key setup, block, CTR, and CBC proofs

## Related

- [armv7 AES modes](/quest/m3/verified-armv7/aes-modes-cells.md) - connects the same armv7 lane proofs into armv7's AES mode APIs and `verified.toml`
