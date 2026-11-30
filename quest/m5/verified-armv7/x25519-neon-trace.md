# [M] x25519_NEON's trace is secret-independent

## Goal

BoringSSL's `x25519_NEON`, which armv7 runs for X25519's shared secret on CPUs with NEON, is proven on the AArch32 model to branch and access memory independently of the scalar and the point, as the [armv7 epic](/quest/m5/verified-armv7/README.md) asks of every routine.

## Plan

- `X25519_NEON_SUBROUTINE_CORRECT` in `proofs/hol-light/armv7/x25519_neon.ml` proves functional correctness only. Add a `_SAFE` theorem of the form `proofs/hol-light/armv7/ct_compare_16.ml`'s `CT_COMPARE_16_SAFE` takes. The model's `events` should be a function of `res`, `scalar`, `point`, `pc`, `returnaddress`, and the stack pointer alone. `memaccess_inbounds` should hold every access within the three buffers and the 832 bytes below sp.
- The ladder swaps by masks derived from the scalar's bits and never branches on them, and every loop's count is fixed. The trace should therefore follow the correctness proof's blocks: one lemma per block, composed as `X25519_NEON_CORE` composes the big steps. Check first whether `DISCHARGE_SAFETY_PROPERTY_TAC` handles the 255-bit ladder loop directly.
- Then drop "its constant time is not proven" from `proofs/README.md`'s entry, `proofs/Rind/Armv7/Curve25519.lean`'s and `rind/src/low/arm/curve25519.rs`'s module docs, and ALGORITHMS.md's Sources row, and restate TESTING.md's constant-time column for the routine if it names only the ctgrind test.

## Related

- [armv7's Ed25519](/quest/m5/verified-armv7/curve25519.md) - the X25519 proof this extends landed with it
