# [M] Migrate x86_64 Curve25519 and RSA VG FFI axioms onto SysV CallDesc

## Goal

Replace the remaining x86_64 Curve25519 and RSA per-routine FFI axioms in `proofs/allowed-axioms.jsonl`—X25519 (`vg_x25519_base_ffi`, `vg_x25519_exchange_ffi`, `avx_ifma_x25519_ffi`), Ed25519 (`vg_ed25519_key_pair_ffi`, `vg_ed25519_sign_ffi`, `vg_ed25519_verify_ffi`, `avx_ifma_ed25519_verify_ffi`), and RSA (`ifma_crt_ffi`, `rsa_ifma_public_ffi`, plus `rsa_vg_precompute_ffi` if retained after [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md))—with closed family rules under `sysv_x86_64_call` targeting `SysV` `CallDesc`, with `#check_spec_boundary` entry and output satisfiability witnesses and zero new `CallBoundary.lean` exemptions.

Non-goals: migrating x86_64 P-256/P-384/ML-KEM or AES/VAES FFI axioms (owned by sibling quests in this epic) or changing assembly bytes.

## Plan

1. **Migrate each family onto closed `SysV` `CallDesc` rules and `*Audit.lean` modules:**
   - Convert X25519 (IFMA + AVX-IFMA if kept after [isa-two-tier-budget-audit](/quest/m0/proof-speed/isa-two-tier-budget-audit.md)), Ed25519 (IFMA + AVX-IFMA if kept), and RSA (IFMA public/CRT + ADX precompute if kept after [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)) onto `SysV` `CallDesc` via `admin/vg-bridges` / `admin/assembly-wrapper-bindings` (never adding bespoke `*Binding.lean` files).
   - Instantiate VG execution evidence inside `*Audit.lean` modules so `VerifiedGarbage.Spec.{X25519,Ed25519,Rsa}*` drops out of the converted theorems' trusted axiom types.
   - Add `#check_spec_boundary ... using *_possible` in each family's `Boundary/<Family>.lean` so zero new exemptions enter `CallBoundary.lean`.
2. **Retire replaced axioms and verify:**
   - Delete every retired `*_ffi` axiom from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - evaluates retiring `rsa_vg_precompute_ffi`
- [Audit and prune unproven microarch-stepping, crossover, and VEX re-encoding tiers](/quest/m0/proof-speed/isa-two-tier-budget-audit.md) - evaluates retiring `avx_ifma_*_ffi`
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses migrated x86_64 families
- [Badge an unaudited operation ?² when two sources prove it](/quest/m4/second-source-badge.md) - watches `vg_x25519_exchange_ffi` retirement
