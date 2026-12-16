# [M] Refine all 21 bn_mul_mont AArch64 instruction forms against Sail in ArmPilot

## Goal

Refine all 21 `bn_mul_mont` `Rind.AArch64.Instr` forms introduced by [kixel-ai/rind#2098](https://github.com/kixel-ai/rind/pull/2098) against the pinned Sail Armv9.4-A model in `ArmPilot`, mark all 21 rows `sail` in `proofs/verified-garbage/Cosim/aarch64-inventory.txt`, and update `proofs/README.md` with the updated pilot coverage and remaining exclusions.

Non-goals: changing the `bn_mul_mont` routine proofs (`BnMulMont.lean` already encodes all three paths) or refining the 9 unrelated non-`bn_mul_mont` unmarked inventory rows (`andImmW`, `ld1S`, `ldrSSp`, `ldrbSp`, `negW`, `stpQ`, `strQRegShl`, `subhnS`, `ubfxW`).

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ refine all 21 `bn_mul_mont` AArch64 instruction forms against the pinned Sail model in `ArmPilot` (rejected: relying on hardware cosimulation alone).

Done: 13 forms whose words decode to clauses `admin/import-sail` already imports (`adcsZeroLeft`, `cmpFp`, `extrZeroLeft`, `ldrPost`, `loadFp`, `movSp`, `movZero`, `nop`, `saveFp`, `stpBack`, `stpZeros`, `subToSp`, `tstLow`) have refinements, `rindCovered` and `RindLegal` entries (`ldrPost` requires `t ≠ n`), witness coverage, inventory guards and decoding examples, and are marked `sail`. `proofs/README.md` lists them and the remaining eight.
Their `bv_decide` proofs in `ArmPilot/MontWords.lean` add native axioms to `rindPilot`, so the `rindPilot` list in `ArmPilot/Axioms.lean` is stale until refreshed from the `#guard_msgs` output; `admin/prove lean ArmPilot` fails until then.

Remaining: the 8 forms whose words need new Sail clauses.

- `addFromSp`, `subFromSp`: ADD/SUB (extended register), `UXTX` with SP as the first source.
- `ldrPre`: 64-bit LDR (immediate), pre-index.
- `strPost`: 64-bit STR (immediate), post-index.
- `ldrReg`: 64-bit LDR (register), `LSL #0`, base a register or SP.
- `ldur`, `stur`: 64-bit LDUR/STUR (unscaled, negative offsets), `stur` storing XZR.
- `stpPost`: 64-bit STP, post-index.

For each, add the `PILOT` key in `admin/import-sail`, regenerate `ArmPilot/Generated` from a fresh capture, then mirror the existing proofs: words in `ArmPilot/MontWords.lean`, semantics beside the family (`Transfer.lean`, `Pair.lean`, `Mont.lean`), a `rindPilot` bullet, `RindLegal` premises (`ldrPre`/`strPost` `t ≠ n`, `stpPost` `t ≠ n ∧ u ≠ n`), inventory guards and examples. Then mark the rows `sail`, drop the eight from the README exclusion, and refresh the `rindPilot` axiom list in `ArmPilot/Axioms.lean` from the `#guard_msgs` output again.

- Verify: run `sh/subshell.sh vg -- admin/prove lean ArmPilot`, `admin/prove vg`, and `just ci` (`ledger`, `audit`, etc.).

## Waiting

- Agent on a Linux host with Lean: run `sh/subshell.sh vg -- admin/prove lean ArmPilot` at this head and replace the `rindPilot` `#guard_msgs` block in `ArmPilot/Axioms.lean` with the printed list, which should add only `_private.ArmPilot.MontWords.0.ArmPilot.mont_{regs,imms,transfers,frame}._native.bv_decide.*` entries. Check: the rerun passes and no other axiom changed.

- Maintainer (PC): run `admin/sail-snapshot` with the eight new `PILOT` entries on a Linux AArch64 host with the pinned Sail 0.20.3 (recipe and snapshot SHA in `admin/sail/provenance`), then `admin/import-sail --capture` to regenerate `ArmPilot/Generated`. Check: `admin/import-sail` reports no mismatch and the generated `dispatch` returns the new `Fields` for the bn_mul_mont words.

## Closes

- [#2107](https://github.com/kixel-ai/rind/issues/2107)

## Related

- [Track the AArch64 bignum proof migration](/quest/m3/verified/hol-light-to-lean/aarch64-bignum.md) - sibling tracker for the AArch64 `bn_mul_mont` Lean proofs
- [Prove AArch64 four-limb Montgomery multiplication in Lean](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-4x.md) - shares the registered `bn_mul_mont` instruction forms
- [Prove AArch64 eight-limb Montgomery squaring and dispatch in Lean](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sqr8x.md) - shares the registered `bn_mul_mont` instruction forms
