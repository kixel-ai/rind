# [XL] armv7's ChaCha20-Poly1305 is proven

## Goal

The ARMv7 ChaCha20 cipher and ChaCha20-Poly1305 seal and open paths are proven against RFC 8439 on every CPU tier, so `cipher::ChaCha20`, ChaCha20-Poly1305, and XChaCha20-Poly1305 earn the ✓ on armv7 with and without NEON.

## Plan

- Runs: aws-lc's `ChaCha20_ctr32_neon` from 192 bytes where the CPU has NEON and `ChaCha20_ctr32_nohw` otherwise (`low/arm/chacha_armv4.rs`), after HACL*'s state setup (`low/arm/chacha20.rs`); for Poly1305 with NEON, aws-lc's `openssl_poly1305_neon2_addmulmod` and `openssl_poly1305_neon2_blocks` under rind's Rust port of `poly1305_arm.c` (`low/arm/poly1305_arm.rs`), and without NEON, libcrux's HACL* streaming Poly1305 (`low/portable/poly1305.rs`); and the separate-pass glue (`low/generic/chacha20poly1305.rs`, `mid/chacha20poly1305.rs`, `mid/xchacha20poly1305.rs`).
- Spec: the HOL Light proofs state their results against the fork's RFC 8439 spec, `thirdparty/s2n-bignum/common/chacha20poly1305.ml`, which `Rind/S2nChaCha20Poly1305.lean` proves equal to `Rind/Spec.lean`'s for a 32-byte key and a 12-byte nonce.
- Done in [kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295): `proofs/hol-light/armv7/chacha_armv4.ml`'s `CHACHA20_CTR32_NOHW_SUBROUTINE_CORRECT` proves that `ChaCha20_ctr32_nohw`, called in place on a nonempty buffer as `chacha20_ctr32` calls it, leaves the buffer the spec's `chacha20_encrypt` under the key, the 32-bit block counter (which wraps, as in the spec), and the nonce. It covers the routine from entry to return for a caller in A32 or T32, so every armv7 target. It assumes SP and the key and counter-and-nonce pointers 4-byte aligned; the code, the buffer, the key, the counter and nonce, and the 176-byte frame below SP each below 2^32; the frame apart from the other four; and the buffer apart from the code. `admin/prove` extracts `ChaCha20_ctr32_nohw-32..ChaCha20_ctr32_neon`, from the constants before the integer routine through the NEON routine's end, and has an armv7 `session`. Its constant time is not yet proven.
- What remains, one GitHub issue each (maintainer, 2026-12-02, [on kixel-ai/rind#1295](https://github.com/kixel-ai/rind/pull/1295#issuecomment-7332608941)), which carries its plan:
  - [kixel-ai/rind#1360](https://github.com/kixel-ai/rind/issues/1360) [XL]: `ChaCha20_ctr32_neon`'s functional proof.
  - [kixel-ai/rind#1359](https://github.com/kixel-ai/rind/issues/1359) [L]: both ChaCha20 routines' `_SAFE` theorems, in parallel with the NEON proof.
  - [kixel-ai/rind#1361](https://github.com/kixel-ai/rind/issues/1361) [XL]: the NEON Poly1305 routines and rind's Rust port around them.
  - [kixel-ai/rind#1362](https://github.com/kixel-ai/rind/issues/1362) [L]: the HACL* Poly1305 path without NEON, the Lean composition, and the AEAD glue, taking the NEON contracts as hypotheses until they land.
  - [kixel-ai/rind#1358](https://github.com/kixel-ai/rind/issues/1358) [XS]: one copy of the ChaCha20 byte lemmas the x86_64 and armv7 proofs both carry.
- Add armv7's `chacha20poly1305/*` and `xchacha20poly1305/*` entries to `benchmarks/verified.toml` only once the composition holds with no NEON hypothesis left. An armv7 entry names no `cpu`, since rind-cpuid reads no armv7 features, so it covers both tiers, as [the epic's README](/quest/m5/verified-armv7/README.md) requires.

## Related

- [Portable ChaCha20-Poly1305 proofs](/quest/m5/verified/chacha20-poly1305-portable.md) share the RFC 8439 spec and the separate-pass glue.
