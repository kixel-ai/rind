# [S] Prove direct key-loader and panic-freedom theorems for all 18 ECDSA signing descriptors

## Goal

Prove and pin direct key-loading and panic-freedom theorems for all 18 exported ECDSA signing descriptors across `x86_64`, `aarch64`, and `armv7` using a single factored per-curve argument, keeping quote guards until Aeneas translates function pointers.

## Plan

`rind/src/high/signature/ecdsa.rs` exports 18 `sign::*` descriptors (nine `*_ASN1` and nine `*_FIXED`), while `proofs/Rind/X86_64/EcdsaDispatch.lean` currently models only `P256_SHA256_FIXED`, `P384_SHA384_FIXED`, and `P521_SHA512_FIXED`, and `proofs/Rind/X86_64/AnyKey.lean` separately projects only three `*_ASN1` descriptors for PKCS#8 dispatch.

Decided 2026-12-17 (maintainer, `/quest-import`): ✅ prove direct key-loading and panic-freedom theorems for all 18 exported `sign::*` descriptors across `x86_64`, `aarch64`, and `armv7` in a parallel sibling quest to [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md), matching [kixel-ai/rind#2177](https://github.com/kixel-ai/rind/pull/2177)'s coverage of all 18 `verify::*` statics (rejected: deferring the remaining 15 signing descriptors to [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md); folding them into `parsers-and-entries.md`).

- Factor one curve-parametric key-loader model and proof per curve (`P256`, `P384`, `P521`) across all three constructors (`from_pkcs8`, `from_sec1`, and `from_scalar_and_public_key`, preserving the relevant `armv7` bounds) so the shared per-curve loading argument is proven once per curve.
- Instantiate and quote-check the descriptor projections for all 18 exported `sign::*` statics across `x86_64`, `aarch64`, and `armv7`, checking the matrix against `rind/src/high/signature/ecdsa.rs` and keeping theorem claims scoped to key-loading and panic-freedom (distinct from signing format or verification).
- Reuse the modeled `sign::*_ASN1` descriptors in `proofs/Rind/X86_64/AnyKey.lean` (and its aarch64 copy once available) instead of its ad-hoc `asn1Loader` projections.
- Pin compiled witnesses (`#check_witness`) and axiom sets (`#print axioms`) for every descriptor on each target so an omitted descriptor or mismatched mapping fails the build.
- Keep source quote guards for the untranslated function-pointer portions and register them in [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md) for retirement once Aeneas translates function pointers.
- Verify with `admin/prove lean` (quote checks, kernel replay, and compiled axiom audit) and update `proofs/README.md`.

## Closes

- [#2188](https://github.com/kixel-ai/rind/issues/2188)

## Related

- [parsers-and-entries](/quest/m2/tcb/panic-freedom/parsers-and-entries.md) - sibling panic-freedom quest running in parallel
- [aeneas-fn-pointers](/quest/m2/verified/aeneas-fn-pointers.md) - tracks retiring the function-pointer quote guards once Aeneas translates them
