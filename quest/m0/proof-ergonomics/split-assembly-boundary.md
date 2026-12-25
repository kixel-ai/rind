# [S] Split monolithic AssemblyBoundary.lean into per-family boundary checks

## Goal

Replace the single monolithic `proofs/Rind/X86_64/AssemblyBoundary.lean` and `proofs/Rind/Aarch64/AssemblyBoundary.lean` sink files (each `import all`-ing 40+ assembly proof modules and listing every constant-time theorem in one central `run_cmd checkTimed` call) with per-family boundary modules discovered automatically by `admin/lean-modules` and `lake`, so assembly proof PRs stop colliding on one file and `--changed` stops re-elaborating unrelated families.

Non-goals: weakening `rind.checkTimed`, `checkSpecBoundary`, `CallBoundary.lean` exemption checks, or changing `CallDesc` calling-convention rules (`quest/m1/foundations/generic-abi-descriptor.md`).

## Plan

Evidence: `proofs/Rind/X86_64/AssemblyBoundary.lean` (251 lines, 40+ `import all` modules) caused 12 merge conflicts in 300 Claude transcripts, and `proofs/Rind/Aarch64/AssemblyBoundary.lean` (363 lines) churned 33 times in the last 600 commits; every assembly-binding PR must edit the same central import block and `checkTimed` array.

Implementation guidance:
1. **Per-family boundary modules**:
   - Split `proofs/Rind/<Arch>/AssemblyBoundary.lean` into focused per-family modules (e.g., `proofs/Rind/<Arch>/<Family>Boundary.lean` or a `proofs/Rind/<Arch>/Boundary/<Family>.lean` directory) where each family imports only its own assembly proofs + `Rind.CallBoundary` + `Rind.<Arch>.{SysVProof,Aapcs64Proof}` and runs `checkTimed` / `checkSpecBoundary` for its own routines.
   - Keep a small completeness check in `admin/lean-modules` (or a thin generated check module) verifying that **every** generated call descriptor in `Rind.<Arch>.Generated.AssemblyLinked` (and every family not in `CallBoundary.exemptions`) is covered by at least one per-family boundary module, preserving the exact "no described call without a constant-time theorem" guarantee that monolithic `AssemblyBoundary.lean` enforced.
2. **Update tooling & docs**:
   - Update `admin/lean-modules`, `admin/prove`, `quest/m1/foundations/generic-abi-descriptor.md`, and `proofs/docs/layout.md` (unless [prune-proof-docs](/quest/m0/prose-diet/prune-proof-docs.md) already deleted it) references from monolithic `AssemblyBoundary.lean` to the per-family boundary modules.
3. **Verify**:
   - Add a negative test confirming that dropping one described routine's constant-time theorem from its family boundary module fails the completeness check.
   - Run `just prove lean --changed` and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - adds migrated families to per-family boundary modules instead of one monolith
- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - complementary merge-conflict elimination
