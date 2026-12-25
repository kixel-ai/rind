# [L] Extract shared Rind.Asm.Hoare proof library and enforce maxHeartbeats budget

## Goal

Factor the duplicated per-file assembly Hoare/leakage verification boilerplate (`Pub` in 48 files, `Runs` in 39, `Pre` in 29, `Holds` in 19, `Keeps` in 10, `Ready` in 8) into one parameterized `Rind.Asm.Hoare` library with `step_block` / `frame_solve` tactics for x86_64 (`VG`/`Kraken`) and AArch64 (`ArmPilot`/`Sail`), prove it out on two high-churn pilot files, and enforce a hard `maxHeartbeats <= 1_000_000` lint on newly added proofs (with a shrink-only allowlist for existing files), so assembly proofs stop driving the highest Lean retry rates and 40M-heartbeat elaboration tails.

Non-goals: mass-rewriting all existing passing assembly proofs beyond the two pilot migrations, weakening constant-time or memory-frame postconditions, or altering ISA instruction semantics.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ enforce a hard `maxHeartbeats <= 1_000_000` gate in `admin/lean-modules` on newly added proofs (with a shrink-only allowlist for existing >1M files such as `Rsaz*`) alongside `Rind.Asm.Hoare` + 2 pilot migrations (rejected: report-only `maxHeartbeats` warning).

Evidence: Across 350 Codex rind sessions, assembly/ISA proofs dominated Lean compile-error churn (`Rind/X86_64/Taint.lean` 106, `CopyRow.lean` 99, `Kraken/Moves.lean` 68, `Kraken/Table.lean` 63, other `Kraken/*` 86); 406 of 1,964 tracked `.lean` files (20.7%) crank `set_option maxHeartbeats` (20+ `Rsaz*` files at 40,000,000 = 200× default), 291 raise `maxRecDepth`, and 205 disable `linter.unusedSimpArgs`.

Implementation guidance:
1. **Shared `proofs/Rind/Asm/Hoare.lean` & tactics (`proofs/Rind/Asm/Tactics.lean`)**:
   - Define parameterized Hoare + constant-time trace combinators (`Runs`, `Runs.seq`, `Runs.post`, `Runs.conseq`, `Runs.frame`, `PubAgree`, register/memory preservation predicates `Keeps`/`MemDisjoint`) instantiated cleanly for both x86_64 (`VG`/`Kraken`) and AArch64 (`ArmPilot`/`Sail`).
   - Provide a dedicated `@[asm_simp]` simp set and two focused tactics: `step_block` (sequences straight-line basic blocks without unfolding whole instruction tables into `whnf`) and `frame_solve` (discharges untouched callee-saved registers, stack frame bounds, and non-overlapping buffer preservation).
   - Document the shared conventions in `proofs/Rind/Asm/Hoare.lean`'s module docstring ([prune-proof-docs](/quest/m0/prose-diet/prune-proof-docs.md) deletes `proofs/docs/assembly.md`) so agents stop reinventing local `Runs`/`Pub`/`Pre` in every new assembly proof.
2. **Validate on 2 high-churn pilot migrations**:
   - Migrate 1 x86_64 proof (`proofs/Rind/X86_64/CopyRow.lean` or a `Kraken/*` refinement module) and 1 AArch64 Sail/ArmPilot proof (e.g., `proofs/Rind/Aarch64/GhashPmullAsm.lean` or `AesBlock.lean`) onto `Rind.Asm.Hoare` + tactics, measuring before/after line count and elaboration heartbeats/wall time.
3. **Hard `maxHeartbeats` budget lint (`admin/lean-modules`)**:
   - Add a check in `admin/lean-modules` rejecting any `set_option maxHeartbeats N` with `N > 1_000_000` (or `0`, which disables the limit) outside a shrink-only allowlist file (`admin/lean-heartbeats-allowlist`, pre-populated with current >1M files and their current ceilings so ceilings can only decrease, never increase or admit new files).
   - Add a negative test in `admin/lean-modules-test` verifying that a new file with `set_option maxHeartbeats 2000000` or an allowlisted file raising its ceiling fails.
4. **Verify**:
   - Run `just prove lean --changed`, `admin/lean-modules-test`, and `just ci`, confirming zero verdict changes and lower elaboration time/heartbeats on both pilot modules.

## Hosts

- linux - Lean elaboration and proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - future x86_64 ISA proofs reuse `Rind.Asm.Hoare`
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - future AArch64 Sail proofs reuse `Rind.Asm.Hoare`
