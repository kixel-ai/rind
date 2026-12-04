# [XL] armv7's bitsliced AES-CTR is proven

## Goal

`bsaes_ctr32_encrypt_blocks` (with `_bsaes_key_convert` and `_bsaes_encrypt8_alt`) is proven on the AArch32 model against FIPS 197 and `aes_ctr32_block` (`proofs/hol-light/armv7/aes_ctr32_spec.ml`) for in-place runs of 8 or more blocks (as `NeonKey::ctr32` / `bsaes_blocks` calls it), with secret-independent control flow and memory accesses (`_SAFE`).

## Plan

Split from [neon-aes](/quest/m5/verified-armv7/neon-aes.md) after [kixel-ai/rind#1296](https://github.com/kixel-ai/rind/pull/1296) (decided 2026-12-02, maintainer, [comment](https://github.com/kixel-ai/rind/pull/1296#issuecomment-7331652643)).

- Add an `admin/prove` extraction for `rind/src/low/arm/aws_lc/bsaes-armv7.s`. Because `bsaes_cbc_encrypt` sits between `_bsaes_const` and `bsaes_ctr32_encrypt_blocks` and calls `_bsaes_decrypt8`, extract `_bsaes_decrypt8..bsaes_ctr32_encrypt_blocks` (or teach `admin/prove` to ignore calls inside unreachable routines).
- Prove the bitsliced 8-block core from `_bsaes_encrypt8_alt` to `bx lr` (nothing on rind's CTR path enters `_bsaes_encrypt8`'s four-instruction prologue), with CTR's register preconditions (`q0` to `q7` counter blocks byte-reversed per 32-bit word, `q8 = .Lbsaes_REVM0SR`, `q9` reversed round-0 key, `r4` next bitsliced round key, `r5` round count, `r6 = .Lbsaes_SR`), then apply it with `AARCH32_BIGSTEP_TAC`.
- Check for an existing formal proof of the bitsliced AES S-box circuit (s2n-bignum, Fiat, Jasmin) before writing one; otherwise prove one output-bit lemma per circuit bit against `vpaes_encrypt.ml`'s `aes_sbox_table` and discharge across the 8 blocks with `BITBLAST_RULE` (generalizing nonlinear atoms and renaming leftover NEON scratch with `FORGET_TAC`).
- Take the round keys in `bsaes_schedule n ks` form (`proofs/hol-light/armv7/bsaes_schedule.ml`: FIPS 197 round key j at byte 16 * j as `bsaes_round_key`, each 32-bit word little-endian) and, as a separate precondition, `word (n + 1)` at byte 240, both of which `VPAES_ENCRYPT_KEY_TO_BSAES_FIPS197_SUBROUTINE_CORRECT` in `vpaes_encrypt_key_to_bsaes.ml` proves `NeonKey::new`'s conversion writes; `BSAES_ROUND_KEY_WORDS` gives each word.
- Prove secret-independent control flow and memory access (`memaccess_inbounds` and `events`, per [the armv7 epic's conventions](/quest/m5/verified-armv7/README.md#aarch32-assembly-proofs)), treating round keys, counter blocks, and plaintext as secret.
- Replay `admin/prove hol-light armv7`.

## Related

- [neon-aes-gcm-lean](/quest/m5/verified-armv7/neon-aes-gcm-lean.md) - composes this proof in Lean

## Closes

- [#1367](https://github.com/kixel-ai/rind/issues/1367)
