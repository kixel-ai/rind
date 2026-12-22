# [L] armv7's AES block, AES-CTR, and AES-CBC rows earn the ✓

## Goal

The armv7 AES block, CTR, header protection and CBC cells in the benchmark report earn the ✓ once every tier's proofs depend only on audited foundations. Keep each cell at `?` while any dependency remains unaudited.

## Plan

- Audit the AArch32 extension to HOL Light used by the crypto-extension and NEON routines. The armv7 entries name no CPU feature, so they must cover those routines and the portable 32-bit implementation together.
- Keep the bounded CTR result separate from the general one. `Rind.Armv7.AesCtr128` states the API through `aesCtr128` for AES-128 and AES-256 with a 128-bit counter and fewer than 2^32 input bytes. Only this domain is grounded in HACL*'s `Spec.Agile.CTR`.
- Follow [the remaining AES mode specs](/quest/m2/tcb/spec-grounding/aes-modes.md) for AES-192, other counter widths, longer messages, CBC and PKCS#7 padding. Retain the general CTR and CBC theorems in the inventory until each reported operation has an audited specification covering its full domain.
- Replay the kernel and render the report with strict Lean checks before changing the verdicts in `benchmarks/verified.toml`.
