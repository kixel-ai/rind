# [M] The RSA and ECDSA verification statics without a dispatch model are proven panic-free

## Goal

Every RSA and ECDSA verification static that `rind` keeps and that `proofs/Rind/X86_64/RsaDispatch.lean` and `EcdsaDispatch.lean` do not model has a `PanicFree` theorem for its verifier, in the statement shape [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) states, pinned in `Rind/<Arch>/Axioms.lean` on every target that proves RSA or ECDSA verification. Non-goal: RSA's `PKCS1_SHA384`, `PKCS1_SHA512`, `PSS_SHA384`, and `PSS_SHA512`, which [RsaDispatch](/proofs/Rind/X86_64/RsaDispatch.lean) models and `parsers-and-entries` covers.

## Plan

Split from `parsers-and-entries` (maintainer, 2026-12-13, [kixel-ai/rind#1851](https://github.com/kixel-ai/rind/pull/1851#issuecomment-7680121875)): ✅ a sibling quest for the unmodeled verification statics, with RSA's SHA-384 and SHA-512 ones folded into `rsa-sign` (rejected: keeping all of them in `parsers-and-entries`).

- **The statics** (`rind/src/high/signature/rsa.rs`, `ecdsa.rs`):
  - RSA PSS with any salt length: `verify::PSS_SHA256_ANY_SALT`, `PSS_SHA384_ANY_SALT`, and `PSS_SHA512_ANY_SALT`.
  - RSA legacy: `verify::legacy::PKCS1_SHA1`, `PKCS1_1024_SHA1`, `PKCS1_1024_SHA256`, `PKCS1_1024_SHA512`, and `PKCS1_3072_SHA384`.
  - ECDSA with a digest other than the curve's own, in both `_ASN1` and `_FIXED` encodings for each of `P256_SHA384`, `P256_SHA512`, `P384_SHA256`, `P384_SHA512`, `P521_SHA256`, and `P521_SHA384`.
- **Route** — Extend the quote-checked models in `RsaDispatch.lean` and `EcdsaDispatch.lean` to these statics and derive `PanicFree` from each verifier's total-correctness theorem. For both legacy SHA-1 statics, use `RsaVerify.lean`'s `verify_pkcs1_sha1_spec`, which already applies `Sha.lean`'s `sha1_hashSpec`. The new model lines retire with the dispatch models under [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md).
- **Pin and replay:** pin every theorem in `Rind/<Arch>/Axioms.lean`, check it under `admin/prove lean`, and list it in `proofs/README.md`'s Panic freedom section.

## Related

- [Public hostile-input parsers and verification/decapsulation entry points are proven panic-free in Lean](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - states the `PanicFree` shape and hypotheses these theorems take
