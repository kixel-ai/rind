# [L] armv7's vpaes key schedule is proven

## Goal

`vpaes_set_encrypt_key` is proven on the AArch32 model to write `vpaes_schedule n (FIPS 197 key expansion of key)` for 128-, 192-, and 256-bit keys, the round-key form `vpaes_encrypt.ml`'s and `vpaes_ctr32.ml`'s theorems assume. `vpaes_set_encrypt_key`, `vpaes_encrypt`, and `vpaes_ctr32_encrypt_blocks` each have a theorem that their control flow and memory accesses depend on no secret (the key, its schedule, or the data).

## Plan

- The routine and its helpers (`_vpaes_key_preheat`, `_vpaes_schedule_core`, `_vpaes_schedule_192_smear`, `_vpaes_schedule_round`, `_vpaes_schedule_low_round`, `_vpaes_schedule_transform`, `_vpaes_schedule_mangle`) sit inside `vpaes_ctr32_mc`, the `_vpaes_consts..vpaes_ctr32_encrypt_blocks` bytes `proofs/hol-light/armv7/vpaes_ctr32.ml` already extracts, so this proof reuses that list rather than extracting again. `NeonKey::new` in `rind/src/low/arm/vpaes_armv7.rs` is the caller; the proof covers the key lengths `key_bits` accepts.
- The fork's `common/fips197.ml` has AES-128 and AES-256 key expansion only. Add an AES-192 key expansion in its own spec file, shared with x86_64 and aarch64, unless [the crypto-extension quest](/quest/m5/verified-armv7/aes-crypto-extension.md) has added one first.
- The schedule's math (the T transform `vpaes_tb`, `mix3`, the `sr` rotations, the `0x5b` and `0x63` offsets) is in the [epic's Plan](/quest/m5/verified-armv7/neon-aes/README.md) and `vpaes_encrypt.ml`'s `vpaes_key`. Prove the core once per round shape (`_vpaes_schedule_round` and its low variant) and compose with `AARCH32_BIGSTEP_TAC`, as `VPAES_ENCRYPT_CORE_CORRECT` does for the cipher.
- The key is a secret, so the proof also states secret-independent control flow and memory access, following `proofs/hol-light/armv7/ct_compare_bytes.ml`'s `memaccess_inbounds` and events-trace form, the only armv7 proofs that state it so far. It adds the same statement for `vpaes_encrypt` and `vpaes_ctr32_encrypt_blocks`, whose theorems are functional only, since all three share vpaes's code and extraction.
