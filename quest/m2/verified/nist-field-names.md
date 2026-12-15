# [XS] Rename the NIST field-representative lemmas out of the Swu namespace

## Goal

The field-representative lemmas in `proofs/Rind/X86_64/P256Mont.lean` and `proofs/Rind/X86_64/NistField.lean` (`P256.Swu`, `P384.Swu`, `P521.Swu`: `repr`, `R`, `value`, `mul`, `sqr_n`, `as_affine_spec`, and the rest) and `swuMont` take names that say what they are, now that no simplified SWU map uses them, and every importer (`P256Decompress`, `P384Decompress`, `EcdsaPublicKey`, `P521`, `P521Msm`, `P521Keygen`, and both targets' `Axioms.lean`) uses the new names. The theorems' statements and proofs are otherwise unchanged.

## Plan

- Decided 2026-12-12 (maintainer, on [kixel-ai/rind#1813](https://github.com/kixel-ai/rind/pull/1813)): ✅ keep the `Swu` namespace in that PR, which only moves the lemmas, and rename them here (rejected: renaming in the move).
- Rename `P256.Swu` to `P256.Field`, and likewise for P-384 and P-521, and `swuMont` to `fieldMont`, unless a name is taken; rename the `#print axioms` pins with them, and update `NistField.lean`'s module comment.
- `admin/prove lean` checks the result on x86_64, aarch64 and, for P-256, armv7.
