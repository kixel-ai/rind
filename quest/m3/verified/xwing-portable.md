# [M] X-Wing is proven on the portable backend

## Goal

Portable X-Wing key generation, encapsulation, and decapsulation earn the strict ✓ in `benchmarks/verified.toml` once portable X25519 lands.

## Plan

- Complete the X-Wing part of [the portable ML-KEM proof](https://github.com/kixel-ai/rind/pull/1808). Instantiate the shared construction and public KEM model as [aarch64 without SHA-3 instructions](/proofs/Rind/Aarch64/XWingNoSha3.lean) does, using the portable ML-KEM-768 dispatch proof and the portable SHA-3 and SHAKE contracts. Cover the cached public key, key and ciphertext parsing, and both outcomes of unbounded sampling.
- Pin the public theorems in `proofs/Rind/Portable/Axioms.lean`, document their scope, and render the benchmark report.

## Required

- [Portable X25519](/quest/m3/verified/x25519-portable.md) - proves the base-point and peer-share multiplications
