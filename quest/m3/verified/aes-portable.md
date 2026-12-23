# [XL] Prove the portable backend's key wrap, QUIC masks and one-shot AES-GCM

## Goal

Prove AES key wrap, QUIC header protection, and one-shot AES-GCM through the
portable backend's exported APIs on both 32-bit and 64-bit targets. The
`Portable.Aes` and `Mcu.Aes` translations already prove `cipher`'s AES keys,
block, CTR, and CBC APIs, over `Rind/Portable/{AesSchedule,AesKey,AesModesLow}.lean`.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`; supersedes the 2026-12-14
AFK decision to wait on armv7's 32-bit `aes_nohw.c` inverse cipher): ✅
build on the shared
`u32` lane proofs on both 32-bit and 64-bit targets, dropping the old 64-bit
word proofs and armv7 inverse-cipher dependency. Prove
[incremental sealing](/quest/m3/verified/gcm-sealer.md) separately across
backends because it carries counter and GHASH state between calls.

- **Key wrap**: `mid/aes_kw.rs` goes through `u64::{from_ne_bytes,to_ne_bytes,to_be}`,
  whose only model, `Rind/CoreLittleEndian.lean`, is
  [barred from these translations](/proofs/docs/spec-tests.md) because the
  portable backend also runs on big-endian targets. First write the register
  as explicit big-endian bytes within the 3% speed budget, or model the
  conversions for both byte orders. Then add `mid::aes_kw` to `admin/prove`'s
  `portable_cipher` and copy `Rind/X86_64/AesKw.lean`.
- **QUIC masks**: the base translations declare `mid.aes.Aes` opaque in
  `Rind/{Portable,Mcu}/FunsExternal.lean`. Move QUIC into a `Symmetric` family
  above `Aes`, as armv7 does, and delete those declarations.
- **One-shot GCM**: reuse armv7's `PartsFor` (`Rind/Armv7/AesGcm.lean`) in both
  translations, with the integer GHASH fold over each width's word product and
  the generated MCU `AeadDispatch`'s rejection of AES keys removed. Cover
  custom IVs, truncated tags, and failed opens.
- For 32-bit buffer growth keep the generic contract assuming successful
  `Extend`. For concrete `Vec<u8>` appends use the MCU
  [growth bound](/proofs/Rind/Mcu/ChaCha20Poly1305Api.lean#L225) of at most
  `2^30` bytes after extension so even doubling the old capacity fits
  `isize::MAX`. The x86_64 proofs' `Usize.max` bound alone is insufficient.
- Apply the [composition rule](/quest/m2/verified/README.md#composition-rule)
  to both translations. Pin each API theorem's axioms and update the proof
  ledger. Register the measured operations in `benchmarks/verified.toml`, the
  proven CTR and CBC ones included.

## Related

- [armv7 AES modes](/quest/m3/verified-armv7/aes-modes-cells.md) - connects the same armv7 lane proofs into armv7's AES mode APIs and `verified.toml`
