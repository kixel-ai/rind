# [S] Prove Ed448 key constructors and verifier on aarch64

## Goal

Share the portable Curve448/Ed448 point proofs onto the existing `Aarch64.Curve448` translation and prove and pin the Ed448 signing-key constructor, public-key constructor, and verifier on aarch64, unblocking aarch64 outer-wrapper and `KeyPair::from_pkcs8` panic-freedom.

## Plan

`proofs/Rind/X86_64/Curve448Points.lean` currently places `-- BEGIN x86_64` at line 1441, causing `admin/prove`'s aarch64 copy step to strip ~875 lines of architecture-independent portable Ed448 point, compression, and verification proofs before `IfmaDispatchValid` starts at line 2320, even though `Aarch64.Curve448` already translates the Ed448 Rust code.

- Narrow `-- BEGIN x86_64` in `proofs/Rind/X86_64/Curve448Points.lean` (updating `admin/prove`'s copy step if needed) so the portable Curve448/Ed448 point proofs are shared onto `Rind/Aarch64/Curve448Points.lean` against the already-extracted `Aarch64.Curve448` translation.
- Prove the aarch64 Ed448 signing-key constructor, public-key constructor, and verifier directly against the portable calls (without x86_64's `IfmaDispatchValid`), verifying both valid PKCS#8/public keys and panic-free rejection of malformed keys and wrong-length signatures.
- Pin compiled witnesses (`#check_witness`) and axiom sets (`#print axioms`) in `proofs/Rind/Aarch64/Axioms.lean`, reporting constructor/verifier coverage separately from the outer wrappers and `KeyPair::from_pkcs8` dispatcher owned by [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md).
- Verify with `admin/prove lean` (kernel replay and compiled axiom audit) and update `proofs/README.md`.

## Closes

- [#2187](https://github.com/kixel-ai/rind/issues/2187)

## Related

- [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - consumes these aarch64 Ed448 proofs for outer wrappers and KeyPair::from_pkcs8
