# [L] Prove AArch64 generic s2n-bignum leakage contracts in Lean

## Goal

Prove branch and memory-address trace equality for the AArch64 generic routines covered by `proofs/Rind/Aarch64/Generated/S2nBignum.lean`, including `bignum_eq`. Compare runs with the same public inputs and memory layout and potentially different secret limbs.

## Plan

- Use rind's verified-garbage AArch64 model for the transliterated instruction blocks. Preserve the upstream HOL Light functional contracts.
- State the public lengths, pointers, and any public control inputs for each routine. Cover its full emitted block, including the unequal-length and zero-length paths where supported. For `bignum_eq`, stop at the final RET's offset, where rind's inline block ends.
- Check Linux and Apple instruction bytes and cosimulate the instructions used by the leakage proofs. Keep the existing constant-time checks until a surviving check traces the matching Rust wrappers.
- Prove each routine with `Rind/Aarch64/Taint.lean`'s `check`: list its block in `RindIsa/Proven.lean`'s `provenBlocks`, which `admin/prove lean`, `admin/apple-bytes` and `admin/prove vg` already cover, and add any missing instruction to `RindIsa/AArch64.lean`, the cosimulation and `check`'s soundness proof.
- `bignum_eq`: `Rind/Aarch64/BignumEqCt.lean`, adding scaled register-offset LDR, CSET on EQ and a layout for its branch into the m-loop's test (`ArmPilot.entry_layout`).
- `bignum_cmp_lt`: `Rind/Aarch64/BignumCmpLtCt.lean`, adding CSET on CC and SBCS to the zero register. Its branches use existing layouts.
- `bignum_mux`: `Rind/Aarch64/BignumMuxCt.lean`, with the selector secret, adding STR by a register offset scaled by 8.
- `bignum_modadd` and `bignum_modsub`: `Rind/Aarch64/BignumModAddCt.lean` and `BignumModSubCt.lean`, adding STR by a register offset, ADDS and SUBS of the zero register, MVN of a register, and `check`'s rule for LDR by a register offset.
- Completed: `bignum_demont` and `bignum_montmul` now have transliterated structured blocks, proven-block registrations, taint checks, and assembly witnesses.
- Remaining: `bignum_modinv`, including its control-flow layout and instruction coverage.

## Related

- [PR #1926](https://github.com/kixel-ai/rind/pull/1926) identified the missing leakage theorem while switching `bignum_eq` to the upstream functional proof.
