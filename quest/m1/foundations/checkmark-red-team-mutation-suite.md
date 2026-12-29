# [S] Add end-to-end ✓ red-team mutation tests

## Goal

Build an automated end-to-end `✓` red-team mutation test suite covering the full pipeline (`admin/hol-axioms`, `admin/prove-bytes`, `admin/apple-bytes`, `admin/lean_dependencies.py`, `admin/ledger`, and `admin/bench-report`) so every planted defect—wrong axiom, swapped arguments, corrupted spec, unreviewed shim, mismatched assembly bytes, unsatisfiable ABI constructor, or stale evidence—is mechanically refused a `✓`.

Non-goals: running the axiom-consistency and Sail-Keccak spikes (split into [axiom-consistency-spike](/quest/m1/foundations/axiom-consistency-spike.md) and [sail-keccak-spike](/quest/m1/foundations/sail-keccak-spike.md) so both run immediately without waiting on [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)).

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ add an end-to-end `✓` red-team mutation test suite AND run throwaway spikes for axiom-bundle consistency structures and Sail-native aarch64 Keccak (rejected: skipping red-team tests; skipping the two spikes).

- **End-to-end `✓` red-team mutation suite (`admin/`):**
  - Extend [PR #2494](https://github.com/kixel-ai/rind/pull/2494)'s classifier mutation tests across the entire trust boundary:
    1. Mutate a generated HOL Light Lean axiom (drop a premise, swap two operands, widen a postcondition) → `admin/prove bytes` (`admin/hol-axioms check <statements.json> <out>`) and hash-pinned `HUMAN_REVIEWED_FOUNDATIONS` must both reject; mutate an upstream HOL Light proof or statement snapshot → `admin/prove hol-light` must reject.
    2. Mutate an assembly byte or constant-table relocation (Linux and macOS) → `admin/prove-bytes` / `admin/apple-bytes` must reject.
    3. Mutate a transliterated spec or reached `Core.lean`/dispatch shim definition → transitive hash check must reject `✓`.
    4. Introduce an unreviewed or unsatisfiable `*Linked` constructor → statement-channel classifier and `#check_spec_boundary` must reject.
    5. Age `benchmarks/lean-proofs.json` or inject consecutive scheduled failures → freshness check must flag stale / demote `✓`.
  - Wire the fast offline mutations into `just ci` and any Lean/byte mutations into `prove.yml`.

## Role

- advice - red-team threat modeling requires judgment

## Hosts

- linux - Lean replays and byte checks run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Prove every *Linked ABI constructor satisfiable and fix copyrow bounds](/quest/m1/foundations/abi-axiom-satisfiability.md) - supplies the `#check_spec_boundary` entry/output satisfiability checks exercised by mutation 4

## Related

- [Spike bundling live ✓ axioms into a concrete consistency structure](/quest/m1/foundations/axiom-consistency-spike.md) - sibling throwaway spike running in parallel without waiting on `abi-axiom-satisfiability`
- [Spike proving aarch64 Keccak directly over ArmPilot Sail](/quest/m1/foundations/sail-keccak-spike.md) - sibling throwaway spike running in parallel without waiting on `abi-axiom-satisfiability`
