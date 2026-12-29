# [S] Spike proving aarch64 Keccak directly over ArmPilot Sail

## Goal

Run a time-boxed throwaway spike and record a measured go/no-go verdict in `docs/sail-keccak-spike.md` (following [docs/hol-light-replay.md](/docs/hol-light-replay.md)): prototype proving `sha3_keccak_f1600` (or `sha3_keccak_f1600_alt`) directly in Lean over `ArmPilot` Sail so `aarch64 sha3` could delete its HOL Light axiom once [the three conditions](/proofs/docs/aarch64-sail.md#the-aarch64-sail-pilot) hold.

Non-goals: landing the spike prototype into production proofs or replacing the existing HOL Light Keccak proof before the three Sail conditions hold (moving it onto unaudited `ArmPilot` now would cost `aarch64 sha3` its `✓`).

## Plan

Split from [checkmark-red-team-mutation-suite](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) on 2026-12-28 (whose Plan noted this spike has no prerequisites and may run independently ahead of the mutation suite; settled 2026-12-22 by the maintainer).

- On a throwaway branch/scratch module, prototype proving `sha3_keccak_f1600` (or `sha3_keccak_f1600_alt`) directly over `ArmPilot` against `Rind.Sha3` / `Rind.SymCrypt` so `aarch64 sha3` drops its HOL Light axiom entirely.
- Measure proof LOC, wall-clock build and `kernel-replay` time, peak RSS, and `bv_decide` certificate count.
- Write a crisp go/no-go recommendation in `docs/sail-keccak-spike.md` comparing Sail-native Lean proofs vs keeping locally replayed + human-reviewed HOL Light axioms.

## Role

- advice - go/no-go spike evaluation requires judgment

## Hosts

- linux - Lean replays and `ArmPilot` Sail run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Add end-to-end ✓ red-team mutation tests](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) - sibling red-team mutation suite
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - tracks the three conditions before `ArmPilot` can earn `✓`
