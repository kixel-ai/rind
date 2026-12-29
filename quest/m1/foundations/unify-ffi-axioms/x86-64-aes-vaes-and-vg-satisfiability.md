# [M] Migrate x86_64 AES/VAES FFI axioms and VG satisfiability witnesses

## Goal

Finish the remaining x86_64 symmetric FFI migrations and clear all four VG family exemptions in `proofs/Rind/CallBoundary.lean`:

- Replace `vg_aes_ctr_vaes_ffi` (plus the three `vg_aes_gcm_*_ffi` axioms only if not already dropped by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)) and `VaesUpdate`'s two assumptions (`avx2_update_spec`, `avx512_update_spec`) with closed `sysv_x86_64_call` rules targeting `SysV` `CallDesc` and `#check_spec_boundary` satisfiability witnesses.
- Move the four already-unified x86_64 VG families in `CallBoundary.lean`'s `exemptions` (`vgchacha20`, `vgchacha20poly1305`, `vghmac`, `vgpoly1305` — 9 constructors) onto `SysV` `CallDesc` / fixed run relations with `*_possible` witnesses and delete all four lines from `exemptions` (leaving only the 2 `descriptor` lines owned by [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

Non-goals: migrating x86_64 Curve25519/RSA/NIST/ML-KEM FFI axioms (owned by sibling quests in this epic) or migrating `vaescbc`/`vpaes` bespoke bindings (owned by [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md)).

## Plan

1. **Migrate `vg_aes_ctr_vaes_ffi`, remaining `vg_aes_gcm_*_ffi` (if kept), and `VaesUpdate`:**
   - Move `vg_aes_ctr_vaes_ffi` (and any retained `vg_aes_gcm_*_ffi`) and `X86_64/VaesUpdate` (`avx2_update_spec`, `avx512_update_spec`) onto closed `SysV` `CallDesc` rules with `#check_spec_boundary ... using *_possible` witnesses and `*Audit.lean` instantiations, retiring their per-routine axioms from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
2. **Clear the 4 x86_64 VG `exemptions` in `proofs/Rind/CallBoundary.lean`:**
   - Give `sysv_x86_64_call.{vgchacha20, vgchacha20poly1305, vghmac, vgpoly1305}` fixed run relations and `*_possible` entry/output satisfiability witnesses (per [abi-axiom-satisfiability](/quest/m1/foundations/abi-axiom-satisfiability.md)) and remove those 4 lines from `CallBoundary.lean`'s `exemptions`.
3. **Verify:**
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - drops `vg_aes_gcm_*_ffi` independently
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - clears 4 of the 6 remaining `CallBoundary.lean` exemptions
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses migrated x86_64 families
- [Imported theorems' axioms are generated, not hand-restated](/quest/m2/verified/axiom-generation/README.md) - retires `X86_64/VaesUpdate` before locking the final ledger rule
