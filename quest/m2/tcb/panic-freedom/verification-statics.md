# [M] The RSA and ECDSA verification statics without a dispatch model are proven panic-free

## Goal

Every RSA and ECDSA verification static that `rind` keeps and that `proofs/Rind/X86_64/RsaDispatch.lean` and `EcdsaDispatch.lean` do not model has a `PanicFree` theorem for its verifier, in the statement shape [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) states, pinned in `Rind/<Arch>/Axioms.lean` on every target that proves RSA or ECDSA verification. Non-goal: RSA's `PKCS1_SHA384`, `PKCS1_SHA512`, `PSS_SHA384`, and `PSS_SHA512`, which [rsa-sign](/quest/m1/rsa-sign.md) models and `parsers-and-entries` covers.

## Plan

Split from `parsers-and-entries` (maintainer, 2026-12-13, [kixel-ai/rind#1851](https://github.com/kixel-ai/rind/pull/1851#issuecomment-7680121875)): ✅ a sibling quest for the unmodeled verification statics, with RSA's SHA-384 and SHA-512 ones folded into `rsa-sign` (rejected: keeping all of them in `parsers-and-entries`).

- **The statics** (`rind/src/high/signature/rsa.rs`, `ecdsa.rs`):
  - RSA PSS with any salt length: `verify::PSS_SHA256_ANY_SALT`, `PSS_SHA384_ANY_SALT`, and `PSS_SHA512_ANY_SALT`.
  - RSA legacy: `verify::legacy::PKCS1_SHA1`, `PKCS1_1024_SHA1`, `PKCS1_1024_SHA256`, `PKCS1_1024_SHA512`, and `PKCS1_3072_SHA384`.
  - ECDSA with a digest other than the curve's own: `verify::P256_SHA384_ASN1`, `P256_SHA512_ASN1`, `P384_SHA256_ASN1`, `P384_SHA512_ASN1`, `P521_SHA256_ASN1`, and `P521_SHA384_ASN1`.
- **Route:** extend `RsaDispatch.lean` and `EcdsaDispatch.lean`'s quote-checked models to these statics (each a `verification(...)` or `with_ecdsa!` call over code the models already reach), prove each verifier's total correctness over the hash it names where that hash has a proven `HashSpec`, and derive `PanicFree` from it; prove `PanicFree` directly where no such spec exists (SHA-1). The new model lines join [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md)'s retirement list under `RsaDispatch.lean` and `EcdsaDispatch.lean`.
- **Pin and replay:** pin every theorem in `Rind/<Arch>/Axioms.lean`, check it under `admin/prove lean`, and list it in `proofs/README.md`'s Panic freedom section.

## Required

- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - states the `PanicFree` shape and hypotheses these theorems take
