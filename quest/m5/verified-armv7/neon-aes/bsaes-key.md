# [M] armv7's vpaes-to-bsaes key conversion is proven

## Goal

`vpaes_encrypt_key_to_bsaes` is proven on the AArch32 model to turn a schedule in `vpaes_schedule n ks` form into the schedule `bsaes_ctr32_encrypt_blocks` reads, stated so [the bitsliced CTR proof](/quest/m5/verified-armv7/neon-aes/bsaes-ctr32.md) can assume it. The same theorem states that its control flow and memory accesses depend on no secret (the schedule).

## Plan

- The routine and `_vpaes_convert_consts` sit inside `vpaes_ctr32_mc` (`proofs/hol-light/armv7/vpaes_ctr32.ml`), so the proof reuses that extraction. `NeonKey::new` in `rind/src/low/arm/vpaes_armv7.rs` runs it once at setup.
- State the output as the FIPS 197 round keys `ks` in the layout `_bsaes_key_convert` reads, so the bitsliced proof's precondition is plain round keys rather than vpaes's transformed form. Agree on that layout with the bitsliced CTR quest before either states its theorem.
- The schedule is secret, so state secret-independent control flow and memory access too, in `proofs/hol-light/armv7/ct_compare_bytes.ml`'s form.
