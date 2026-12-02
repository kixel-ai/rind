# [M] armv7's NEON AES-GCM is composed in Lean

## Goal

`proofs/Rind/Armv7/AesGcm.lean` proves that `AesGcm::new` on a CPU with NEON but not the crypto extension keys `.Neon a` with `PartsFor` its `Arm<NeonKey, NeonTable>`, and extends `RunsAesGcm` and `aes_gcm_new_spec` to that tier, so armv7's NEON AES and AES-GCM earn the ✓ once the crypto-extension tier does too.

## Plan

- Restate the HOL Light theorems for `NeonKey::new`, `encrypt_block`, and `ctr32` (`vpaes_encrypt.ml`, `vpaes_ctr32.ml`, and the Required quests) as Lean axioms, as `Rind/Armv7/GhashNeon.lean` does for GHASH, and check them with `#bv_axioms` in `Rind/Armv7/Axioms.lean`. `neon_new_ghashFor` already gives `PartsFor`'s table field.
- `ctr32` splits a run between bsaes and vpaes (`bsaes_blocks`, `add32`); prove that split computes the run's CTR.
- The ✓ needs each restated routine's constant-time statement as well as its functional one (the [epic's Plan](/quest/m5/verified-armv7/neon-aes/README.md) says which quest adds each).
- Update `ALGORITHMS.md`, `proofs/README.md`, and `vpaes_armv7.rs`'s module doc, and add the armv7 cells only when every tier a row represents is proven.

## Required

- [armv7's vpaes key schedule](/quest/m5/verified-armv7/neon-aes/key-schedule.md) - `NeonKey::new`'s vpaes schedule
- [armv7's vpaes-to-bsaes key conversion](/quest/m5/verified-armv7/neon-aes/bsaes-key.md) - `NeonKey::new`'s bsaes schedule
- [armv7's bitsliced AES-CTR](/quest/m5/verified-armv7/neon-aes/bsaes-ctr32.md) - `ctr32` from eight blocks on
