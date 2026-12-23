# [L] armv7's AES block, AES-CTR, and AES-CBC rows are proven and registered at ?

## Goal

`benchmarks/verified.toml` carries armv7 entries (`status = "assumed"`, `?`, because armv7's crypto-extension and NEON assembly proofs rest on Rind's unaudited AArch32 HOL Light ISA extension) for the AES block and AES-CTR row (`cipher::Aes`, `cipher::AesCtr`, and AES header protection) and the AES-CBC row: `cipher::Aes`, `AesCtr`, `AesCbcEncryptingKey`, and `AesCbcDecryptingKey` are proven on armv7 down to every tier's routines, as x86_64's and aarch64's `Rind/<Arch>/AesModesApi.lean` prove theirs.

## Plan

Decided 2026-12-22 (maintainer, [kixel-ai/rind#1982](https://github.com/kixel-ai/rind/pull/1982#issuecomment-7961277117)): ✅ carry over only the ARMv7 cipher API proofs from [kixel-ai/rind#1982](https://github.com/kixel-ai/rind/pull/1982), and add the report entries here once every tier is proven (rejected: carrying [the no-NEON decryption and CBC proofs](https://github.com/kixel-ai/rind/pull/1982#issuecomment-7958433885) over the old `aes_nohw.c` port).

On the crypto extension and NEON, `Rind/Armv7/AesModes.lean` proves `cipher::Aes`, header protection, and the backend modes, and `Rind/Armv7/AesModesApi.lean`, which `admin/prove` writes from x86_64's, composes `AesCtr` and the CBC keys (padding included) over them. `Rind/Armv7/AesCtr128.lean` states CTR at a 128-bit counter through `aesCtr128`, which `Rind.HaclAesEq` grounds in HACL*'s spec. An armv7 entry names no CPU feature (`admin/bench-report`'s `CPU_FEATURES` has none for armv7), so it needs the portable tier proven too:

- **No NEON.** Remove the opaque declarations for `low::portable::aes_ctr::apply`, `aes_cbc::encrypt` and `decrypt`, and `AesDecKey::decrypt_block` from `Rind/Armv7/Aes/FunsExternal.lean`, and connect the shared lane proofs from [aes-nohw-lanes](/quest/m3/verified/aes-nohw-lanes.md) into `Rind/Armv7/AesModes.lean`.
- Then widen `ModeKeyIs`, `ModeDecKeyIs`, `CpuAsm`, and `RunsAesAsm` in `AesModes.lean` to the portable tier, as `Rind/Armv7/AesGcm.lean`'s `RunsAesGcm` covers all three, which widens the API theorems with them.
- Add the two `verified.toml` entries as `status = "assumed"` (`?`, citing Rind's unaudited AArch32 HOL Light ISA extension as well as any ungrounded CTR/CBC/PKCS#7 specs in [aes-modes](/quest/m2/tcb/spec-grounding/aes-modes.md)) with their proof strings and links. The CBC rows time the padded calls, so their entry must name `rind.armv7.aes_cbc_encrypt_vec_spec` and `rind.armv7.aes_cbc_decrypting_key_decrypt_spec`, not only the whole-block theorems. No CBC key-setup entry's `since` may predate `cf2c81cd9` ([kixel-ai/rind#2315](https://github.com/kixel-ai/rind/pull/2315)), which rewrote `expand_dec_key`; date each entry from the last change to the code its theorems cover, including the lane port.

## Required

- [Share the bitsliced AES lane implementation and proofs across portable and armv7](/quest/m3/verified/aes-nohw-lanes.md) - supplies armv7's no-NEON decryption, CTR, and CBC proofs over the shared lane implementation
