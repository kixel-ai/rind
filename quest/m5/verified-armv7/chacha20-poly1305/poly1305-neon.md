# [XL] armv7's NEON Poly1305 is proven

## Goal

On armv7 with NEON, `low::arm::poly1305_arm::Poly1305Neon` computes RFC 8439's Poly1305 tag for every key and every split of the message into `add_bytes` calls. aws-lc's `openssl_poly1305_neon2_addmulmod` and `openssl_poly1305_neon2_blocks` are proven on the AArch32 model, constant time included, and rind's Rust port of `poly1305_arm.c` around them is proven in Lean.

## Plan

- HOL Light, in a new `proofs/hol-light/armv7/poly1305_arm.ml`. Prove `openssl_poly1305_neon2_addmulmod` (`r = x * y + c` per lane, mod 2^130 − 5) and `openssl_poly1305_neon2_blocks` over two interleaved accumulators of 26-bit limbs (`Fe1305x2`: lane 0 in the even words, lane 1 in the odd ones), with the limb bounds each leaves for the next call. Prove a `_SAFE` theorem for each as well.
- Extraction: add an `admin/prove` row, `armv7 poly1305_arm.bin openssl_poly1305_neon2_blocks..openssl_poly1305_neon2_addmulmod`. Add a `.size` directive for `openssl_poly1305_neon2_addmulmod` in `poly1305_arm.rs`'s `global_asm!`, since `poly1305_arm_asm.s` gives its routines none. kixel-ai/rind#1295 drafted both, then dropped them, because a row with no proof file fails `admin/prove hol-light armv7`.
- Lean: extract `low/arm/poly1305_arm.rs` through Aeneas and prove it against `Rind/Spec.lean`'s Poly1305: key clamping, the buffered partial blocks, combining the two lanes, the final reduction, and the tag's encoding. Restate the routines' theorems as axioms about the opaque wrappers in `Rind/Armv7/`, recorded in `Axioms.lean`, as `Rind/Armv7/GhashNeon.lean` restates GHASH's. `Rind/Poly1305Limbs.lean`, which the x86_64 and aarch64 proofs share, may serve the limb arguments.
- If [the Lean composition](/quest/m5/verified-armv7/chacha20-poly1305/aead.md) has landed with this contract as a hypothesis, discharge it. Once the NEON ChaCha20 contract is discharged too, add armv7's `benchmarks/verified.toml` entries, as the composition's plan says.
- Update `poly1305_arm.rs`'s header, which says neither part is verified, and `proofs/README.md`.
