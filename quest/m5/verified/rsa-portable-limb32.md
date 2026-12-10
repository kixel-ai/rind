# [L] The portable backend's RSA verification is proven on 32-bit limbs

## Goal

RSA-2048 PKCS#1 v1.5 and PSS verification on the portable backend earn the ✓ on 32-bit targets too, wasm32 without `wide-arithmetic` and 32-bit microcontrollers, which run `low::generic::mont` over `low::generic::limb32`: `benchmarks/verified.toml`'s portable rows drop their "on 64-bit limbs" restriction.

## Plan

Found by [the portable backend's RSA verification](https://github.com/kixel-ai/rind/pull/1085), which proved `low::generic::mont` over 64-bit limbs only, since `admin/prove` translates the portable backend on x86_64, where `rind_limb` is 64.

- Translation: a second portable pass under `--cfg rind_limb="32"`, as CI's 32-bit-limb check builds, with the RSA proofs `admin/prove` writes from x86_64's copied to it as to the 64-bit pass.
- Proof: `Rind/Portable/Mont.lean`'s lemmas over a limb width of either 32 or 64 bits rather than `U64`, and `limb32`'s `join` and `limbs`, which split the 64-bit words `PosInt` holds into limbs and back.
- Report: the two rows' proofs name both widths.

## Required

- [RSA SPKI and PKCS#8 key loading are proven](/quest/m4/verified/der-keys-and-ecdsa-signatures.md) - encodes a public key's PKCS#1 DER on first use on Unix and Windows, so the portable verify rows' timed `PublicKey::new` runs no encoder there

## Related

- [RSA signing is proven](/quest/m4/verified/rsa-sign.md) - runs the same products for its private operation
