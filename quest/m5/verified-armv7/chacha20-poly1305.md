# [XL] armv7's ChaCha20-Poly1305 is proven

## Goal

The ARMv7 ChaCha20 cipher and ChaCha20-Poly1305 seal and open paths are proven against RFC 8439 on every CPU tier.

## Plan

- Prove `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` from `low/arm/chacha_armv4.rs` against the ChaCha20 block spec in `Rind/Armv7/ChaCha20.lean`. Account for aliased input and output, the counter bound, partial blocks, and the public trace. Compose the wrappers through empty inputs and the 192-byte NEON threshold.
- Prove `openssl_poly1305_neon2_addmulmod` and `openssl_poly1305_neon2_blocks` over two interleaved 26-bit-limb accumulators. Use their contracts to verify the Rust port in `low/arm/poly1305_arm.rs`, including key clamping, buffered blocks, reduction, and final tag encoding.
- Without NEON, `low/arm/poly1305.rs` uses libcrux's HACL* streaming Poly1305 through `low/portable/poly1305.rs`. Check that the pinned libcrux source matches HACL*'s proven implementation, restate its streaming contracts against the shared RFC 8439 spec, and prove rind's wrapper meets them.
- Compose both dispatches with the Rust AEAD glue, covering block-zero key derivation, AAD and ciphertext padding, length encoding, tag verification, and the ARMv7 API entry points. Check the bytes and axioms and record coverage for the proven paths.

## Related

- [Portable ChaCha20-Poly1305 proofs](/quest/m5/verified/chacha20-poly1305-portable.md) share the RFC 8439 spec and separate-pass glue.
