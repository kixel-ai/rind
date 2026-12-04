# [M] The x86_64 bignum block proofs stop spending minutes in omega

## Goal

Each of these Lean modules builds in half its baseline CPU time or less, with unchanged theorem statements.

- `bn_mul4x_mont` block proofs in `Rind/X86_64/Mul4xAsm.lean` and `Mul4xTailAsm.lean`.
- `bn_mulx4x_mont` block proofs in `Mulx4xAsm.lean`.
- `bn_sqrx8x_internal` block proofs in `Sqrx8xAsm.lean` and the modules running its extended block tactic, `Sqrx8xBlocks.lean`, `Sqrx8xSetup.lean`, `Sqrx8xShiftBlocks.lean`, and `Sqrx8xTriChunks.lean`.
- The portable Montgomery proofs, including the CIOS loop, in `Rind/Portable/Mont.lean`.

Measure user plus system CPU seconds separately for each module. The goal is for `omega` to stop being the costliest tactic.

Non-goals: weakening a statement or a side condition, or replacing a checked proof with an axiom, `native_decide`, or `bv_decide`'s compiled checker, which [the TCB ledger](/proofs/README.md#tcb--axiom-ledger) would have to trust.

## Plan

Measured 2026-11-27 with `profiler = true` and `profiler.threshold = 500` over all of `Rind` ([kixel-ai/rind#1176](https://github.com/kixel-ai/rind/pull/1176)): `omega` calls of 0.5 s or more add up to 1,337 s of the corpus's 10,087 CPU seconds, 580 s of them in `Mul4xAsm.lean`, 241 s in `Portable/Mont.lean`, 232 s in `Mulx4xAsm.lean`, and 96 s in `Mul4xTailAsm.lean`. Single calls take 1 to 18 s. In the assembly files they come from the block tactics, `mul4x_block` (`Rind/X86_64/Mul4xRun.lean`) and its copies, whose discharger tries each region a block may touch in turn with `bv_omega`, and whose last step calls `omega`; the per-declaration trace below identifies the dominant calls in the first multiplication block.

Tried on `Mul4xAsm.lean` alone, run beside an unchanged copy under the same load, and refused:

- `omega` without `splitDisjunctions` in the region alternatives: the proofs fail, since `omega` needs case splits for truncated subtraction.
- Clearing the four separation disjunctions before the region alternatives: no change (130 s against 127 s wall).
- `simp only [bitvec_to_nat]` on the goal alone instead of `bv_omega`'s `at *`: 111 s against 115 s wall, within noise.

With Lean 4.35.0 on `desktop`, `set_option trace.profiler true in` on `rind.x86_64.mul4x.first_ok` (through the end of that theorem) attributes 48.03 s to 24 `readW_writeW_sep` discharges inside the 54.11 s block simplification. That rule requires `Apart`. The reported `load64_of` and `store64_of` discharges total 3.39 s. Start with separation of word addresses. Use a shared lemma that lifts separation of disjoint array ranges to `Apart` for indexed words.

A separate baseline of the full `Portable/Mont.lean` module with `-Dprofiler=true -Dprofiler.threshold=500` used 110.31 user and 63.80 system seconds. Two individual `omega` calls near the end of the profiler output took 16.4 s and 11.6 s. A per-declaration trace of `mont_mul_limbs_loop_spec` located the two costly calls in the proofs that updating limb `k - 1` preserves limb `k + 1`, and that the iterator index is within the input list. Both follow from bounds already in the loop context.

On 2026-12-03, direct Lean 4.35.0 builds with compiled imports and profiling disabled gave these full-module baselines on x86_64 Linux. GNU time measured user plus system CPU seconds, including imports, elaboration, kernel checking and writing the `.olean`.

| Module | CPU seconds |
| --- | ---: |
| `Mul4xAsm` | 315.76 |
| `Mul4xTailAsm` | 121.36 |
| `Mulx4xAsm` | 206.29 |
| `Mont` | 174.10 |
| `Sqrx8xAsm` | 10.24 |
| `Sqrx8xBlocks` | 26.26 |
| `Sqrx8xSetup` | 8.46 |
| `Sqrx8xShiftBlocks` | 29.27 |
| `Sqrx8xTriChunks` | 15.44 |

## Waiting

- Maintainer: How should the remaining proof optimization be sequenced with the [Lean module conversion](https://github.com/kixel-ai/rind/pull/1503)? Loading the imports alone for `Sqrx8xSetup` took 4.35 CPU seconds in one control, against 4.23 seconds for the entire file. The conversion changes these imports and also touches the portable Montgomery proofs.
  - Optimize on the converted modules (Recommended) - keep the full-file targets and current baselines, then profile the remaining symbolic execution and portable proofs with the new imports.
  - Restructure the proofs on the current import graph - pursue the same targets immediately and reconcile the overlapping changes with the conversion.

## Related

- [Every Lean file in rind's proofs is a module](/quest/m2/lean-modules.md) - the other lever on the same build
