# [M] Refine all 21 bn_mul_mont AArch64 instruction forms against Sail in ArmPilot

## Goal

Refine all 21 `bn_mul_mont` `Rind.AArch64.Instr` forms introduced by [kixel-ai/rind#2098](https://github.com/kixel-ai/rind/pull/2098) against the pinned Sail Armv9.4-A model in `ArmPilot`, mark all 21 rows `sail` in `proofs/verified-garbage/Cosim/aarch64-inventory.txt`, and update `proofs/README.md` with the updated pilot coverage and remaining exclusions.

Non-goals: changing the `bn_mul_mont` routine proofs (`BnMulMont.lean` already encodes all three paths) or refining the 9 unrelated non-`bn_mul_mont` unmarked inventory rows (`andImmW`, `ld1S`, `ldrSSp`, `ldrbSp`, `negW`, `stpQ`, `strQRegShl`, `subhnS`, `ubfxW`).

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ refine all 21 `bn_mul_mont` AArch64 instruction forms against the pinned Sail model in `ArmPilot` (rejected: relying on hardware cosimulation alone).

- The 21 `Rind.AArch64.Instr` constructors added by #2098 (currently unmarked in `proofs/verified-garbage/Cosim/aarch64-inventory.txt`): `adcsZeroLeft`, `addFromSp`, `cmpFp`, `extrZeroLeft`, `ldrPost`, `ldrPre`, `ldrReg`, `ldur`, `loadFp`, `movSp`, `movZero`, `nop`, `saveFp`, `stpBack`, `stpPost`, `stpZeros`, `strPost`, `stur`, `subFromSp`, `subToSp`, and `tstLow`.
- Extend `proofs/verified-garbage/ArmPilot/Scope.lean` (`rindCovered` and `RindLegal`), the single-instruction refinement proofs, and `proofs/verified-garbage/ArmPilot/Witness.lean` for all 21 forms against the pinned Sail EL0 model, checking parameter ranges, writeback and register-overlap restrictions, SP alignment, NZCV flags, addressing/memory semantics, and boundary/rejected encodings.
- Mark all 21 rows `sail` in `proofs/verified-garbage/Cosim/aarch64-inventory.txt`.
- Update `proofs/README.md` to drop the `#2107` caveat on line 1103 and state accurately which forms `ArmPilot` refines and which other inventory rows remain outside `sail`.
- Verify: run `sh/subshell.sh vg -- admin/prove lean ArmPilot`, `admin/prove vg`, and `just ci` (`ledger`, `audit`, etc.).

## Closes

- [#2107](https://github.com/kixel-ai/rind/issues/2107)

## Related

- [Track the AArch64 bignum proof migration](/quest/m3/verified/hol-light-to-lean/aarch64-bignum.md) - sibling tracker for the AArch64 `bn_mul_mont` Lean proofs
- [Prove AArch64 four-limb Montgomery multiplication in Lean](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-4x.md) - shares the registered `bn_mul_mont` instruction forms
- [Prove AArch64 eight-limb Montgomery squaring and dispatch in Lean](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sqr8x.md) - shares the registered `bn_mul_mont` instruction forms
