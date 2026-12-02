# [XL] armv7's bitsliced AES-CTR is proven

## Goal

`bsaes_ctr32_encrypt_blocks`, with `_bsaes_key_convert` and the `_bsaes_encrypt8_alt` entry it calls, is proven on the AArch32 model against FIPS 197 and `aes_ctr32_block` (`proofs/hol-light/armv7/aes_ctr32_spec.ml`), in the form `NeonKey::ctr32` calls it: runs from eight blocks on, as `bsaes_blocks` in `rind/src/low/arm/vpaes_armv7.rs` picks them, in place. The same theorems state that its control flow and memory accesses depend on no secret (the round keys, counter block, or plaintext).

## Plan

- It lives in `rind/src/low/arm/aws_lc/bsaes-armv7.s` and needs its own `admin/prove` extraction. `admin/prove` resolves only calls whose target lies inside the extracted bytes, and `bsaes_cbc_encrypt`, between `_bsaes_const` and this routine, calls `_bsaes_decrypt8`, which comes first in the file, so extract `_bsaes_decrypt8..bsaes_ctr32_encrypt_blocks` (or teach `admin/prove` to allow calls from routines the proof never enters).
- CTR enters the bitsliced core at `_bsaes_encrypt8_alt`, past `_bsaes_encrypt8`'s four-instruction prologue (nothing on rind's path enters `_bsaes_encrypt8` itself), so prove the core from that entry with the registers CTR sets up as preconditions: q0 to q7 the eight counter blocks, each byte-reversed within its 32-bit words, q8 `.Lbsaes_REVM0SR`, q9 the round-zero key reversed the same way, r4 the next bitsliced round key, r5 the round count, and r6 `.Lbsaes_SR`.
- The key schedule and plaintext are secret, so state secret-independent control flow and memory access too, in `proofs/hol-light/armv7/ct_compare_bytes.ml`'s form.
- The core is a proof that the bitsliced S-box circuit computes the AES S-box. Look for an existing proof of this circuit (s2n-bignum, Fiat, Jasmin) before writing one. `vpaes_encrypt.ml`'s byte lemmas already give the S-box as `aes_sub_byte`, so one route is a lemma per circuit output bit against `aes_sbox_table`, then `BITBLAST_RULE` across the eight bitsliced blocks.
- Assume the key schedule in the form [the key conversion quest](/quest/m5/verified-armv7/neon-aes/bsaes-key.md) states, agreed with it before either theorem is fixed.
- Lessons from the GHASH and vpaes proofs: rename a NEON macro's leftover scratch terms to fresh variables between macros (`FORGET_TAC`), name each Q register's initial value before a D-half write, generalize nonlinear pieces to atoms before `BITBLAST_RULE`, and prove the eight-block core on its own from entry to `bx lr`, applied with `AARCH32_BIGSTEP_TAC`.
