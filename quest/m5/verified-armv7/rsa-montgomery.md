# [XL] armv7's RSA Montgomery multiplication is proven

## Goal

Both ARMv7 Montgomery engines meet the contracts used by the RSA proofs, including their constant-time obligations on private operations.

## Plan

- Prove `bn_mul_mont_nohw` from entry to return at the scalar widths `low/arm/mont.rs` passes. Compose its word-serial multiply-accumulate and final subtraction and copy loops over the extracted A32 bytes. For `k` 32-bit limbs, its frame starts `4k + 52` bytes below entry SP and includes the two incoming stack argument slots above it.
- Prove `bn_mul8x_mont_neon` at eight limbs and at larger multiples of eight. Account for its split 16-bit coefficients and delayed carries, and compose the final subtraction and copy loops. After saving 96 bytes of registers, the routine allocates `16k` bytes at eight limbs or `16k + 128` bytes for larger inputs, then rounds SP down to a 64-byte boundary.
- Prove both full subroutines' traces are public, including the accesses to these stack frames. The modulus width is public and private-prime values are secret.
- Restate both subroutine contracts in Lean. Compose `mont_mul`'s dispatch, including the scalar call with one fewer 32-bit limb when the top half of the modulus is zero and its `reduce_limb` adjustment. Use that contract for `mont_sqr` and check the Rust to assembly limb representation.
- Connect the result to the RSA exponentiation and API proofs, check the bytes and axioms, and record coverage after the proofs also cover the hash and padding each RSA path calls.

## Related

- [The portable backend's 32-bit-limb RSA verification](/quest/m5/verified/rsa-portable-limb32.md) shares the Montgomery contract and limb representation.
- [SHA-1](/quest/m5/verified-armv7/sha1.md), [SHA-256](/quest/m5/verified-armv7/sha256.md), and [scalar SHA-512](/quest/m5/verified-armv7/sha512-scalar.md) supply the hash coverage needed to record the corresponding RSA API paths.
