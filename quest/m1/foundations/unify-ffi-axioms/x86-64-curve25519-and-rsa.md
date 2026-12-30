# [M] Migrate x86_64 Curve25519 and RSA VG FFI axioms onto SysV CallDesc

## Goal

Replace the remaining x86_64 Curve25519 and RSA per-routine FFI axioms in `proofs/allowed-axioms.jsonl`—X25519 (`vg_x25519_base_ffi`, `vg_x25519_exchange_ffi`, `avx_ifma_x25519_ffi`), Ed25519 (`vg_ed25519_key_pair_ffi`, `vg_ed25519_sign_ffi`, `vg_ed25519_verify_ffi`), and RSA (`ifma_crt_ffi`, `rsa_ifma_public_ffi`, plus `rsa_vg_precompute_ffi` if retained after [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md))—with closed family rules under `sysv_x86_64_call` targeting `SysV` `CallDesc`, with `#check_spec_boundary` entry and output satisfiability witnesses and zero new `CallBoundary.lean` exemptions.

Leave assembly bytes unchanged. The [AES and VAES quest](/quest/m1/foundations/unify-ffi-axioms/x86-64-aes-vaes-and-vg-satisfiability.md) covers the remaining symmetric routines.

## Plan

1. **Migrate each family onto closed `SysV` `CallDesc` rules and `*Audit.lean` modules:**
   - Convert X25519 (IFMA + AVX-IFMA, which [PR #3080](https://github.com/kixel-ai/rind/pull/3080) kept), Ed25519 (IFMA), and RSA (IFMA public/CRT + ADX precompute if kept after [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)) onto `SysV` `CallDesc` via `admin/vg-bridges` / `admin/assembly-wrapper-bindings` (never adding bespoke `*Binding.lean` files).
   - Instantiate VG execution evidence inside `*Audit.lean` modules so `VerifiedGarbage.Spec.{X25519,Ed25519,Rsa}*` drops out of the converted theorems' trusted axiom types.
   - Pin VG calls with `#check_spec_boundary ... using *_possible` and their timing theorems in `X86_64/Boundary/VgRoutines.lean`. Keep other pins in `Boundary/<Family>.lean` and add no exemptions to `CallBoundary.lean`.
2. **Retire replaced axioms and verify:**
   - Delete every retired `*_ffi` axiom from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - evaluates retiring `rsa_vg_precompute_ffi`
- [Measure remaining unmeasured VG routines under the 20% bar](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md) - settles remaining x86_64 VG retention so `CallDesc` migration skips dropped routines
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses migrated x86_64 families
