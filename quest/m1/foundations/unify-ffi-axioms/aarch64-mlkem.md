# [S] Migrate AArch64 VG ML-KEM FFI axioms onto Aapcs64 CallDesc

## Goal

Replace the last three per-routine AArch64 FFI axioms in `proofs/allowed-axioms.jsonl` (`rind.aarch64.vg_mlkem768_check_ek_ffi`, `rind.aarch64.vg_mlkem768_encaps_ffi`, and `rind.aarch64.vg_mlkem768_encaps_h_ffi`) with one closed `aapcs64_call.vgmlkem` rule over release words and `CallDesc` (with `#check_spec_boundary` entry/output satisfiability witnesses), clearing every `VerifiedGarbage.Spec` blocker from AArch64 theorems in `benchmarks/lean-proofs.json` and unblocking [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) independently of x86_64.

Non-goals: migrating x86_64 VG `*_ffi` axioms (owned by the sibling x86_64 quests in this epic) or collapsing `aapcs64_call.*` into one axiom (owned by [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md)).

## Plan

1. **Migrate AArch64 VG ML-KEM-768 onto `Aapcs64` `CallDesc` over release words:**
   - Follow the pattern established by AArch64 `vgpbkdf2` ([PR #3114](https://github.com/kixel-ai/rind/pull/3114)) and `vgp256`/`vgp384`/`vgrsa`/`vgsha512`: read AArch64 VG ML-KEM calls from release words via `admin/vg-bridges` / `Aapcs64` `CallDesc`, pass execution evidence to the contract boundary, and instantiate it in `VgMlKemAudit.lean` so `VerifiedGarbage.Spec.MlKem*` drops out of AArch64 top-level theorem closures (`MlKemApi.*`, `XWingApi.*`).
   - Add `#check_spec_boundary` entry and output satisfiability witnesses (`VgWitness.lean`) in `proofs/Rind/Aarch64/Boundary/VgMlKem.lean` with zero new `CallBoundary.lean` exemptions.
2. **Retire the 3 per-routine axioms and verify:**
   - Remove `vg_mlkem768_check_ek_ffi`, `vg_mlkem768_encaps_ffi`, and `vg_mlkem768_encaps_h_ffi` from `proofs/allowed-axioms.jsonl` and `admin/ledger` (confirming zero AArch64 `*_ffi` axioms remain).
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Collapse AArch64 per-family ABI axioms to one audited Sail axiom](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) - unblocked on the ABI-unification side as soon as this lands
- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - clears the last 5 AArch64 `VerifiedGarbage.Spec` entries in `benchmarks/lean-proofs.json`
