# [S] Spike bundling live ✓ axioms into a concrete consistency structure

## Goal

Run a time-boxed throwaway spike and record a measured go/no-go verdict in `docs/axiom-consistency-spike.md` (following [docs/hol-light-replay.md](/docs/hol-light-replay.md)): bundle the axioms of today's live `✓` entries into one Lean `structure`, parameterize the top-level theorems over it, construct one concrete inhabitant proving the axioms are mutually consistent (cannot derive `False`), and confirm that an unfixed `copyrow`-style bound fails instantiation.

Non-goals: landing the spike prototype into production proofs, or modifying `HUMAN_REVIEWED_FOUNDATIONS` / `AWAITING_HUMAN_REVIEW`.

## Plan

Split from [checkmark-red-team-mutation-suite](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) on 2026-12-28 (whose Plan noted this spike has no prerequisites and may run independently ahead of the mutation suite; settled 2026-12-22 by the maintainer).

- On a throwaway branch/scratch module, replace the six axioms under today's live `✓` entries (`aarch64` `curve25519_x25519`, `curve25519_x25519base`, `bignum_eq`, `sha3_keccak_f1600`, `sha3_keccak_f1600_alt`, and `x86_64` `sha3_keccak_f1600`) with fields of one Lean `structure`, parameterize the top-level theorems over an instance, and construct one concrete Lean inhabitant.
- Test the same pattern against the unfixed `copyrow` axiom from [kixel-ai/rind#2552](https://github.com/kixel-ai/rind/issues/2552) to confirm Lean rejects instantiation.
- Measure ergonomics, proof churn, build time, and compatibility with `admin/kernel-replay.lean`, and write a crisp go/no-go recommendation in `docs/axiom-consistency-spike.md`.

## Role

- advice - go/no-go spike evaluation requires judgment

## Hosts

- linux - Lean replays run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Add end-to-end ✓ red-team mutation tests](/quest/m1/foundations/checkmark-red-team-mutation-suite.md) - sibling red-team mutation suite
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - enforces entry/output satisfiability witnesses on `*Linked` ABI constructors
