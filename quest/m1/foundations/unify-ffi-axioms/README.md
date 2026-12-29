# Share closed ABI axioms by calling convention and assembly family

## Goal

Replace every remaining per-routine assembly FFI axiom (27 `*_ffi` axioms—3 on AArch64 and 24 on x86_64—plus `VaesUpdate`'s `avx2_update_spec`/`avx512_update_spec`) with a kernel-checked wrapper theorem using one closed rule per assembly family under `sysv_x86_64_call` or `aapcs64_call` targeting `CallDesc`. Keep each rule limited to calling-convention and linkage facts, with the machine computation proved separately.

Lean follows every constructor in a rule's input relation. Keep unrelated families in separate relations while they rest on different or ungrounded ISA foundations so [their foundations](https://github.com/kixel-ai/rind/issues/2378) do not affect each other's marks; once families sit on `CallDesc` over the same audited ISA (Sail on AArch64, Kraken on x86_64), [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) and [collapse-x86-64-abi-axioms](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) collapse them into one shared calling-convention axiom per audited ISA. Share each rule across variants and parameter sets, and audit each family on each architecture.

## Plan

Split on 2026-12-28 (`/quest-plan` parallel-unblocking audit) into four independently landable parallel child quests covering the exact 27 remaining `*_ffi` axioms and 2 `VaesUpdate` axioms (the 4 already-unified x86_64 VG `CallBoundary.lean` exemptions are owned by [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md) / open PR [#3137](https://github.com/kixel-ai/rind/pull/3137)):

- [aarch64-mlkem](/quest/m1/foundations/unify-ffi-axioms/aarch64-mlkem.md) (`[S]`) — the 3 remaining AArch64 `vg_mlkem768_*_ffi` axioms (unblocks AArch64 ABI collapse independently of x86_64)
- [x86-64-curve25519-and-rsa](/quest/m1/foundations/unify-ffi-axioms/x86-64-curve25519-and-rsa.md) (`[M]`) — 10 x86_64 Curve25519 and RSA `*_ffi` axioms
- [x86-64-nist-and-mlkem](/quest/m1/foundations/unify-ffi-axioms/x86-64-nist-and-mlkem.md) (`[M]`) — 10 x86_64 P-256, P-384, and ML-KEM-768 `*_ffi` axioms
- [x86-64-aes-vaes-and-vg-satisfiability](/quest/m1/foundations/unify-ffi-axioms/x86-64-aes-vaes-and-vg-satisfiability.md) (`[M]`) — x86_64 AES-CTR/AES-GCM `*_ffi` and `VaesUpdate` axioms

Shared rules from earlier stages (2026-12-17):
- Pass execution evidence to each family's existing contract boundary and instantiate it in audit modules (`*Audit.lean`), keeping concrete VG registrations out of ordinary proofs.
- Target the generic `CallDesc` descriptor from [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md) rather than adding new bespoke `*Binding.lean` files.
- Keep every family rule under `#check_spec_boundary` in its architecture's `Boundary/<Family>.lean` with entry and output satisfiability witnesses ([abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)), then retire each replaced assumption from `proofs/allowed-axioms.jsonl` and `admin/ledger`.

## Related

- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - new migrated families use `CallDesc` instead of adding bespoke `*Binding.lean` files
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - closes [#2552](https://github.com/kixel-ai/rind/issues/2552) and enforces entry and output satisfiability witnesses in `#check_spec_boundary`
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - covers statement generation for remaining external-prover axioms
- [Collapse AArch64 per-family ABI axioms to one audited Sail axiom](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) - collapses AArch64 ABI axioms once `aarch64-mlkem` and PR `#2779` land
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses x86_64 ABI axioms once x86_64 families finish migrating
