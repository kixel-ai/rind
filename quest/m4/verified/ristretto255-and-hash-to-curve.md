# [L] ristretto255 and hash-to-curve are proven

## Goal

Lean proves the RFC 9496 ristretto255 operations in `mid/ristretto255.rs` and the RFC 9380 P-256, P-384 and P-521 maps in `mid/hash_to_curve.rs` through Aeneas on x86_64 and aarch64. The protocol proofs reuse these group and hash-to-curve results wherever their suites call them.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ split protocol and group proofs into four quests starting with `ristretto255 + hash-to-curve` as the shared foundation (rejected: one quest per individual protocol; one combined umbrella quest).

- Translate `rind/src/mid/ristretto255.rs` and `rind/src/mid/hash_to_curve.rs` through Aeneas to Lean over the already-proven s2n-bignum field/point axioms (`Edwards25519`, `P256`, `P384`, and `P521` once `/quest/m4/verified/p521.md` lands).
- Prove:
  - RFC 9496 `ristretto255`: canonical decoding (including exact refusal of non-canonical encodings and invalid square roots), encoding, equality (`X1*Y2 == Y1*X2` or `Y1*Y2 == X1*X2`), Elligator2 map (`from_uniform_bytes`), and scalar multiplication (on x86_64 without ADX and on Zen 3, curve25519-dalek's AVX2 formulas, which [the AVX2 multiplication proof](/quest/m4/verified/ristretto255-avx2-mul.md) proves);
  - Compose the shared XMD theorem with the three NIST curves' big-endian reductions and simplified SWU. Prove the projective denominator in `map_to_curve` is nonzero, then show that `sum` returns the group sum for ordinary, equal and opposite inputs even under different projective scales. This last case produces infinity, which `affine_or_small_order` refuses. Appendix J's intermediate field values and affine points check the spec at each step.
  - Prove the NIST `hash_to_scalar` wrappers in `mid/p{256,384,521}/hash_to_curve.rs` reduce the expanded bytes as a big-endian integer modulo the curve order. For ristretto255, prove `Scalar::from_uniform_bytes` reduces the 64 expanded bytes little-endian modulo the scalar order. Both reductions can yield zero. OPRF and FROST can then use XMD for scalars as well as group elements.
  - Trace each other suite to its actual map. OPRF's ristretto255 suite expands 64 bytes and calls the RFC 9496 map above. The two ECVRF suites use RFC 9381 try-and-increment in `high/vrf.rs`, owned by the [ECVRF quest](/quest/m4/verified/protocols-vrf-oprf-frost.md).
- Pin the exported group and hash-to-curve theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`.

The projective equality criterion and the RFC 9496 field constants are checked.
The translated generic `sqrt_ratio` satisfies RFC 9380 Appendix F.2.1.2 for
every prime congruent to 3 modulo 4, given the contracts of its field operations.
Instantiating those contracts for each NIST curve and composing the remaining
Rust operations are still open.

## Waiting

- Maintainer: The goal names RFC 9380 Edwards25519 and nonuniform `encode_to_curve`. Rind ships the three NIST random-oracle suites and ristretto255 derivation. Its Edwards25519 and P-256 ECVRF encoders are RFC 9381 try-and-increment. Which Rust paths should this verification quest cover?
  - Prove the RFC 9380 paths rind ships (Recommended) - keep ECVRF's encoders with the protocol proof and verify each new RFC 9380 suite when it gains a caller.
  - Implement and prove the missing RFC 9380 paths here - extend the quest from verification to new curve functionality.

## Related

- [The AVX2 multiplication proof](/quest/m4/verified/ristretto255-avx2-mul.md) - proves ristretto255's scalar multiplication where x86_64 runs it on AVX2
- [P-521 is proven](/quest/m4/verified/p521.md) - discharges the P-521 curve axioms used by P-521 hash-to-curve
