# [M] Migrate x86_64 NIST curve and ML-KEM VG FFI axioms onto SysV CallDesc

## Goal

Replace the remaining x86_64 NIST curve and ML-KEM-768 per-routine FFI axioms in `proofs/allowed-axioms.jsonl`—P-256 (`vg_p256_public_key_ffi`, `vg_p256_verify_ffi`, plus `vg_p256_ecdh_ffi` only if not already dropped by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md)), P-384 (`vg_p384_public_key_ffi`, `vg_p384_verify_ffi`), and ML-KEM-768 (`vg_mlkem768_check_ek_ffi`, `vg_mlkem768_keygen_ffi`, `vg_mlkem768_encaps_ffi`, `vg_mlkem768_encaps_h_ffi`, `vg_mlkem768_decaps_ffi`)—with closed family rules under `sysv_x86_64_call` targeting `SysV` `CallDesc`, with `#check_spec_boundary` entry and output satisfiability witnesses and zero new `CallBoundary.lean` exemptions.

Non-goals: migrating x86_64 Curve25519/RSA or AES/VAES FFI axioms (owned by sibling quests in this epic) or changing assembly bytes.

## Plan

1. **Migrate each family onto closed `SysV` `CallDesc` rules and `*Audit.lean` modules:**
   - Convert x86_64 VG P-256, P-384, and ML-KEM-768 onto `SysV` `CallDesc` via `admin/vg-bridges` / `admin/assembly-wrapper-bindings` (skipping any routine already deleted by [drop-x86-64-under-20pct](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) or [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md)).
   - Instantiate VG execution evidence inside `*Audit.lean` modules so `VerifiedGarbage.Spec.{EcKey,Weierstrass,P256,P384,Ecdsa,MlKem}*` drops out of the converted theorems' trusted axiom types.
   - Pin VG calls with `#check_spec_boundary ... using *_possible` and their timing theorems in `X86_64/Boundary/VgRoutines.lean`. Keep other pins in `Boundary/<Family>.lean` and add no exemptions to `CallBoundary.lean`.
2. **Retire replaced axioms and verify:**
   - Delete every retired `*_ffi` axiom from `proofs/allowed-axioms.jsonl` and `admin/ledger`.
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Drop already-measured <20% x86_64 VG routines and proofs](/quest/m0/proof-speed/prune-vg-proofs/drop-x86-64-under-20pct.md) - drops `vg_p256_ecdh_ffi` independently
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses migrated x86_64 families
- [Eliminate VG specifications from top-level Rind theorems](/quest/m1/foundations/vg-spec-equivalence.md) - verifies zero `VerifiedGarbage.Spec` entries remain once unification finishes
