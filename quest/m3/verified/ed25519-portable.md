# [M] The portable backend's Ed25519 is proven

## Goal

Ed25519 on rind's portable backend earns the ✓, from the signature API down to curve25519-dalek, reusing armv7's proof as portable X25519 does.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`), from [kixel-ai/rind#1132](https://github.com/kixel-ai/rind/pull/1132).

- `Rind/Armv7/Ed25519.lean` proves armv7's six Ed25519 theorems over dalek's theorems. The portable backend runs the same glue over dalek's serial backend. Carry the proof over with the target renamed, consuming the checked vendored dalek proofs from [the dalek import](/proofs/curve25519-dalek/RIND.md) for `64bit-tables` as well as `32bit-tables`.
- `admin/dalek-closure` must also compare the definitions reached in `64bit-tables`, since the portable backend builds that configuration on 64-bit targets. Extend the check that already covers X25519.
- The portable backend's SHA-512 is already proven (`proofs/Rind/Portable/Sha512Compress.lean`). The proof doesn't take armv7's `sha512-armv4` assumption.
