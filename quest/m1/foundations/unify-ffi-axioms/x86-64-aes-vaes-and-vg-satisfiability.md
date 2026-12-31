# [M] Migrate x86_64 AES/VAES FFI axioms onto SysV CallDesc

## Goal

Finish the remaining x86_64 symmetric FFI migrations. Replace `vg_aes_ctr_vaes_ffi` and `VaesUpdate`'s two assumptions (`avx2_update_spec`, `avx512_update_spec`) with closed `sysv_x86_64_call` rules targeting `SysV` `CallDesc` and `#check_spec_boundary` satisfiability witnesses.

The [Curve25519 and RSA quest](/quest/m1/foundations/unify-ffi-axioms/x86-64-curve25519-and-rsa.md) covers the other remaining x86_64 families.

## Plan

1. **Migrate `vg_aes_ctr_vaes_ffi` and `VaesUpdate`:**
   - Move `vg_aes_ctr_vaes_ffi` and `X86_64/VaesUpdate` (`avx2_update_spec`, `avx512_update_spec`) onto closed `SysV` `CallDesc` rules with `#check_spec_boundary ... using *_possible` witnesses (VG routines through `CallDesc.vg` or `CallDesc.vg7`, pinned in `X86_64/Boundary/VgRoutines.lean`) and `*Audit.lean` instantiations, retiring their per-routine axioms from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
2. **Verify:**
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Measure remaining unmeasured VG routines under the 20% bar](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md) - settles remaining x86_64 VG retention before migrating routines onto `CallDesc`
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses migrated x86_64 families
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - retires `X86_64/VaesUpdate` before locking the final ledger rule
