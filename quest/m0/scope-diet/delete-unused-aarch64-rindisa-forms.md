# [S] Delete unused AArch64 RindIsa instruction forms

## Goal

Delete the ten unused `Rind.AArch64.Instr` constructors (`ld1S`, `ldrSSp`, `ldrbSp`, `strQRegShl`, `subhnS`, and after [drop-aes192-gcm-custom-asm](/quest/m0/scope-diet/drop-aes192-gcm-custom-asm.md) lands, `addLsr`, `ldrD`, `moviZero8`, `stpQPost`, `stpZr`) along with their dead `RindIsa`, `Taint`, `ArmPilot` refinement, and `Cosim` cases, while preserving `ArmPilot.Fields.ld1S` for direct Sail proofs (`Sha1Hw*.lean`) and keeping `just prove vg` and `just prove lean --changed` passing.

Non-goals: removing `ArmPilot.Fields.ld1S` from `ArmPilot/Generated/{Decode,Execute}.lean` or `admin/import-sail`, weakening `Cosim/Inventory.lean` negative `#guard` coverage, or touching any instruction form still used by a registered `RindIsa` program.

## Plan

Ten `Rind.AArch64.Instr` forms in `proofs/verified-garbage/RindIsa/AArch64.lean` have no remaining `RindIsa` callers once [PR #3063](https://github.com/kixel-ai/rind/pull/3063) lands:

- **Group A (already unused since Argon2 moved to Sail):** `ld1S`, `ldrSSp`, `ldrbSp`, `strQRegShl`, `subhnS`.
- **Group B (used only by `AesGcm8x192.lean` / `AesGcm8x192Vector.lean`, dead once #3063 lands):** `addLsr`, `ldrD`, `moviZero8`, `stpQPost`, `stpZr`.

Key constraints:

- **Do NOT remove `ArmPilot.Fields.ld1S`** from `proofs/verified-garbage/ArmPilot/Generated/Decode.lean`, `proofs/verified-garbage/ArmPilot/Generated/Execute.lean`, or `admin/import-sail`. Direct Sail proofs (`proofs/Rind/Aarch64/Sha1HwCode.lean`, `Sha1HwVector.lean`, `Sha1HwRoutine.lean`) use `ArmPilot.Fields.ld1S` directly. Only delete the `Rind.AArch64.Instr.ld1S` constructor and its `RindIsa`, `Taint`, `ArmPilot` refinement, and `Cosim` cases. By contrast, `strQReg` and `subhn` in `admin/import-sail` and `ArmPilot/Generated/{Decode,Execute}.lean` have no consumers outside the deleted `strQRegShl` and `subhnS` refinements (`ArmPilot/Transfer.lean:478,533`), so drop those two from `admin/import-sail` and regenerate.
- **Replace negative `#guard` assertions in `proofs/verified-garbage/Cosim/Inventory.lean:146-147`:** the guards on `.stpQPost` and `.stpZr` (`!(rindForm (.stpQPost .v0 .v1 .x2 1024)).isOk` and `!(rindForm (.stpZr .x0 7)).isOk`) must be replaced with equivalent negative `#guard` checks on surviving `Rind.AArch64.Instr` forms rather than dropped or weakened.

Implementation steps:

1. Confirm `proofs/verified-garbage/Cosim/aarch64-inventory.txt` lists none of the ten forms after `#3063` lands and grep `proofs/` to verify no `RindIsa` program references them.
2. Delete the ten constructors and their semantics, memory/taint, and formatting cases from `proofs/verified-garbage/RindIsa/AArch64.lean` (`:93-105,238-252,496-523,778-796,879-888,943-950,1010-1021,1148-1161`).
3. Delete their cases from `proofs/Rind/Aarch64/Taint.lean` (`:312,331,358-365,634,943-958,995`).
4. Delete their `Rind.AArch64.Instr` refinement and encoding cases from `proofs/verified-garbage/ArmPilot/{Pilot,Scope,Rind,Encode,Transfer,TransferWords,ImmediateWords,Copy,Pair,PairWords,Rust}.lean`, and drop the now-unused `strQReg` and `subhn` entries from `admin/import-sail` before regenerating `ArmPilot/Generated/{Decode,Execute}.lean` (keeping `ArmPilot.Fields.ld1S` intact).
5. Delete their cases from `proofs/verified-garbage/Cosim/Rind.lean` and update `proofs/verified-garbage/Cosim/Inventory.lean:146-147` with replacement negative `#guard` checks on surviving forms; confirm `proofs/verified-garbage/Cosim/aarch64-inventory.txt` stays in sync.
6. Run `just prove vg` on an `aarch64` Linux host (`azure-arm`, since `admin/prove`'s `vg()` only replays `ArmPilot` and diffs `Cosim/aarch64-inventory.txt` when `uname -m` is `aarch64`) and `just prove lean --changed` (and `just ci`) to verify everything compiles and proves cleanly.

## Hosts

- linux - runs `just prove vg` and `just prove lean --changed`
- aarch64 - `just prove vg` only replays `ArmPilot` and diffs `Cosim/aarch64-inventory.txt` on `aarch64` (`azure-arm`)
- nix - provides the Lean / verified-garbage proof toolchain

## Required

- [Drop hand-maintained aarch64 8-way AES-192-GCM assembly and 192-only proofs](/quest/m0/scope-diet/drop-aes192-gcm-custom-asm.md) - removes the last RindIsa callers of `addLsr`, `ldrD`, `moviZero8`, `stpQPost`, and `stpZr`

## Closes

- [#3075](https://github.com/kixel-ai/rind/issues/3075)

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - shrinks the AArch64 RindIsa/ArmPilot refinement surface
