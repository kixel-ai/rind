# [S] rfcx25519 is a concrete, spec-tested RFC 7748 definition

## Goal

`rind.spec.rfcx25519` in `proofs/Rind/Spec.lean` is a concrete RFC 7748 X25519 definition (not an `opaque` uninterpreted constant), proven equal to the vendored VG and BAIF RFC 7748 specs, and tested directly by `admin/spec-tests` against RFC 7748, Wycheproof, and ACVP vectors without `Rind/SpecTest/Upstream.lean`'s stand-in. Every X25519 theorem across `x86_64`, `aarch64`, and `armv7` then states a concrete, executable RFC 7748 function rather than an uninterpreted symbol.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ replace `opaque rfcx25519` with a concrete, spec-tested RFC 7748 definition, placed in `quest/m2/confidence/` (rejected: keeping `rfcx25519` opaque; placing in `m4/verified`). Why: today `Rind/Spec.lean:48` declares `opaque rfcx25519 : Nat -> Nat -> Nat`, so `admin/spec-tests` cannot test `rfcx25519` itself and substitutes `Rind/SpecTest/Upstream.lean`'s copy, leaving an easy critique that s2n-bignum's X25519 theorems only prove equality to an uninterpreted constant.

- **Concrete definition:** Define `rind.spec.rfcx25519` concretely in `proofs/Rind/Spec.lean` following HOL Light's `EC/x25519.ml` (`rfcx25519`), including scalar clamping, top-bit masking of the u-coordinate, the Curve25519 Montgomery ladder mod `2^255 - 19`, and little-endian encoding (matching HOL Light's `Nat -> Nat -> Nat` signature so existing s2n-bignum and `x25519_NEON` axioms keep their shape).
- **Cross-spec bridges:** Prove `rind.spec.rfcx25519` equal to VG's vendored `VG.Spec.X25519` (`proofs/Rind/VgCurve25519.lean`) and BAIF's vendored `curve25519.X25519` (`proofs/Rind/Dalek.lean`), so all three X25519 theorem families (`s2n-bignum`, VG, BAIF) target one verified RFC 7748 function.
- **Executable spec tests:** Remove `rfcx25519`'s stand-in from `proofs/Rind/SpecTest/Upstream.lean` and run `rind.spec.rfcx25519` (or a proven-equal executable twin in `Rind/SpecTest/`) directly in `admin/spec-tests` over the RFC 7748, Wycheproof, ACVP, and random differential cases.
- **Docs:** Update `proofs/README.md` (Trust base and Spec tests) and `quest/m4/verified/README.md`'s composition rule note to reflect that `rfcx25519` is concrete and spec-tested, not opaque.

## Related

- [HOL Light theorems generate their Lean axioms](/quest/m4/verified/axiom-generation/generator.md) - maps HOL Light's `rfcx25519` to this concrete definition in its vocabulary table
- [Correctness announcement](/quest/m4/correctness-announcement.md) - waits on this quest
