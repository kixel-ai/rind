# [S] Refine VG's MOVN and STP Q forms against Sail in ArmPilot

## Goal

Once the December `verified-garbage` import in [kixel-ai/rind#2132](https://github.com/kixel-ai/rind/pull/2132) lands, extend `ArmPilot` (`Scope`, `DataWords`/`Data`, `PairWords`/`Pair`, `Pilot`, `Witness`, `Axioms`), `Cosim/Inventory.lean`, `Cosim/aarch64-inventory.txt` (`sail` marks), and `proofs/README.md` to refine `VG.AArch64.Instr.movn` and `VG.AArch64.Instr.stpq` (including scaled offsets and equal source registers) against the pinned Sail model, verified with `admin/prove lean ArmPilot`, an AArch64 `admin/prove vg` run, and `just ci`.

Non-goals: refining release-Rust `Rind.AArch64.Instr.stpQ`, changing the `bn_mul_mont` forms tracked by [#2107](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sail.md), or capturing a new Sail 0.20.3 slice.

## Plan

Decided 2026-12-16 (maintainer, `/quest-import`): ✅ create a standalone `[S]` quest in `quest/m2/tcb/` blocked on `#2132` landing, scoped strictly to `VG.AArch64.Instr.movn` and `VG.AArch64.Instr.stpq` (rejected: including release-Rust `Rind.AArch64.Instr.stpQ`; folding into reviewed PR `#2132`; leaving open for `#2143` without a quest; closing in favor of encoder + cosimulation).

Before starting, check whether external draft [kixel-ai/rind#2143](https://github.com/kixel-ai/rind/pull/2143) (by `steelhead99x`, targeting the `#2132` branch) is still open, and evaluate it strictly under `quest`'s Contributors security-pass rules (inspect read-only via Git object reads; do not check out or execute untrusted code without maintainer takeover and live `security-pass clear`).

- **No Sail recapture needed**: `.movn` (`proofs/verified-garbage/ArmPilot/Generated/Decode.lean` and `Execute.lean`) and `.stpV` are already present in the pinned Sail 0.20.3 capture, unlike [#2107](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sail.md).
- **Scope and legality**: add `VG.AArch64.Instr.movn` and `VG.AArch64.Instr.stpq` to `ArmPilot.covered` and state their exact operand restrictions in `ArmPilot.Legal` (`proofs/verified-garbage/ArmPilot/Scope.lean`), covering width/shift bounds for `movn` and 16-byte scaled offsets for `stpq` while permitting equal source registers (`t = u`) on stores.
- **Decoding and refinement proofs**:
  - Extend `proofs/verified-garbage/ArmPilot/DataWords.lean` (`wide_words`) and `Data.lean` (`wide_refines`) to prove encoding/decoding and EL0 Sail refinement for `VG.AArch64.Instr.movn`.
  - Extend `proofs/verified-garbage/ArmPilot/PairWords.lean` and `Pair.lean` to prove encoding/decoding and EL0 Sail refinement for `VG.AArch64.Instr.stpq`, including scaled offsets and equal source registers.
  - Wire both into `Pilot.lean` (`ArmPilot.pilot`), add legal execution witnesses in `Witness.lean`, and refresh `#print axioms` snapshots in `Axioms.lean`.
- **Inventory and docs**:
  - Add boundary `#guard` tests in `proofs/verified-garbage/Cosim/Inventory.lean` rejecting out-of-range operands for both forms.
  - Verify the actual `MOVN` and `STP Q` occurrence counts emitted by the landed `#2132` import (issue reported 77 and 396) and mark both rows `sail` in `proofs/verified-garbage/Cosim/aarch64-inventory.txt`.
  - Update `proofs/README.md`'s Sail pilot summary to reflect `VG.AArch64.Instr.movn` and `VG.AArch64.Instr.stpq`.
- **Verification**: run `sh/subshell.sh vg -- admin/prove lean ArmPilot`, full `admin/prove lean`, an actual AArch64 `admin/prove vg` run on the matching revision, and `just ci`.

## Hosts

- linux - `admin/prove vg` runs Linux ELF and emulator cosimulation
- aarch64 - runs the AArch64 `admin/prove vg` inventory check and native CPU cosimulation alongside `admin/prove lean ArmPilot`

## Closes

- [#2139](https://github.com/kixel-ai/rind/issues/2139)

## Related

- [Refine all 21 bn_mul_mont AArch64 instruction forms against Sail in ArmPilot](/quest/m3/verified/hol-light-to-lean/aarch64-bn-mul-mont-sail.md) - separate RindIsa Montgomery inventory tracked under #2107
