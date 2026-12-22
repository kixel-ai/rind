# [L] armv7's AES block, AES-CTR, and AES-CBC rows earn the ✓

## Goal

`benchmarks/verified.toml` carries armv7 entries for the AES block and AES-CTR row (`cipher::Aes`, `cipher::AesCtr`, and AES header protection) and the AES-CBC row, so the report's armv7 cells show the ✓: `cipher::Aes`, `AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` are proven on armv7 down to every tier's routines, as x86_64's and aarch64's `Rind/<Arch>/AesModesApi.lean` prove theirs.

## Plan

Decided 2026-12-22 (maintainer, `/quest-import`, [kixel-ai/rind#1982](https://github.com/kixel-ai/rind/pull/1982#issuecomment-7958433885)): ✅ the takeover of [kixel-ai/rind#1982](https://github.com/kixel-ai/rind/pull/1982) carries over only the ARMv7 cipher API proofs and benchmark report entries, not the no-NEON decryption and CBC proofs over the old `aes_nohw.c` port (rejected: carrying everything).

An armv7 entry names no CPU feature (`admin/bench-report`'s `CPU_FEATURES` has none for armv7), so it needs every tier proven. [The assembly modes](https://github.com/kixel-ai/rind/pull/1856) and [NEON's CBC decryption](https://github.com/kixel-ai/rind/pull/1907) leave two pieces.

- **The cipher API.** armv7's translation (`admin/prove`'s `extract_armv7`) starts at `mid::aes::Aes`, `low::arm::aes_ctr::apply`, and `low::arm::aes_cbc`, so nothing composes `AesCtr` or the CBC keys (padding included) over `Rind/Armv7/AesModes.lean`. `cipher::Aes` re-exports `mid::aes::Aes`, which `AesModes.lean`'s `aes_new` and `aes_encrypt_block` already prove on both assembly tiers, so it lacks only the portable tier below. Translate the rest for armv7 and write `Rind/Armv7/AesModesApi.lean` from x86_64's, as `admin/prove` already writes armv7's `AesGcmApi.lean`, reusing `AesModes.lean`'s `expand_dec_key_spec`, `aes_ctr_apply_spec`, `aes_cbc_encrypt_spec`, and `aes_cbc_decrypt_spec`.
- **No NEON.** Remove the opaque declarations for `low::portable::aes_ctr::apply`, `aes_cbc::encrypt` and `decrypt`, and `AesDecKey::decrypt_block` from `Rind/Armv7/Aes/FunsExternal.lean`, and connect the shared lane proofs from [aes-nohw-lanes](/quest/m3/verified/aes-nohw-lanes.md) into `Rind/Armv7/AesModes.lean`.
- Then widen `ModeKeyIs`, `ModeDecKeyIs`, and `RunsAesAsm` in `AesModes.lean` to the portable tier, as `Rind/Armv7/AesGcm.lean`'s `RunsAesGcm` covers all three, and add the two `verified.toml` entries with their proof strings and links.
- State CTR at a 128-bit counter through `Rind.AesModes`' `aesCtr128`, which `Rind.HaclAesEq` grounds in HACL*'s spec. No audited spec covers the other counter widths, CBC, or PKCS#7 padding yet ([rind#2446](https://github.com/kixel-ai/rind/issues/2446)), so the cells that state through them stay at `?`.

## Required

- [Share the bitsliced AES lane implementation and proofs across portable and armv7](/quest/m3/verified/aes-nohw-lanes.md) - supplies armv7's no-NEON decryption, CTR, and CBC proofs over the shared lane implementation
