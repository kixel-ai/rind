# [L] ARMv7 and MCU bitvector pins check their hypotheses

## Goal

`#bv_axioms` checks joint satisfiability for every theorem it pins, alongside its existing audit of compiled LRAT certificates and other dependencies.

## Plan

Decided 2026-12-14 (afk, /quest-afk): track the custom certificate command separately from the five top-level architecture files’ `#print axioms` checks. Keep the correctness announcement gated on this work.

- [The architecture witness review](https://github.com/kixel-ai/rind/pull/1448) found a second pin command outside the `#print axioms` checks. It covers 99 ARMv7 and 16 MCU theorems in `proofs/Rind/{Armv7,Mcu}/Axioms.lean`. Keep the commands' existing certificate and axiom checks intact.
- ARMv7 shares `Rind.BvAxioms` with x86_64. Use the shared checker on MCU too and enable `rind.requireBvWitness` on both targets, as on x86_64. Place a guarded `#check_witness` before each pin, listing the exact opaque returns and additional axioms.
- Use the existing hash and block-cipher fixtures for ARMv7 and share the Poly1305 and ChaCha20-Poly1305 inputs where the translations agree. Use the per-buffer return contract for random nonces and exercise both separate and appended tags.
- Keep the negative tests for unwitnessed pins and stale named axioms. Replay the two architecture modules with `admin/prove lean`.
