# [S] State FROST wire-decoding theorems over a decoding-only contract

## Goal

Split `FrostGroup.Lawful` into a decoding-only contract and restate FROST's wire-decoding theorems (`public_key_new`, `vss_new`, `commitments_new`, `share_new`, and `from_scalar`) over it so they drop unused SHA, MSM, and AVX CPU hypotheses while full signing proofs remain unchanged.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ extract a decoding-only contract so pure wire-decoding theorems carry only the hypotheses they use (rejected: closing because no `benchmarks/verified.toml` row changes).

- Currently `proofs/Rind/X86_64/FrostGroup.lean` (auto-copied to `Aarch64` by `admin/prove`) bundles hashing, MSM, and wire decoding into one `Lawful` structure, forcing pure wire-decoding theorems (`FrostP256`, `FrostRistretto`, `FrostEd25519`) to carry unused `Sha256Blocks` (excluding aarch64 CPUs without SHA-256 such as Raspberry Pi 4), `RunsSha512`, `MsmS2n` (excluding x86_64 CPUs such as Zen 3), and `MulAvx2` (where unused).
- Extract a base decoding contract (e.g. `DecodeLawful` holding `Rep`, `ScRep`, `elementLen`, `suite_ok`, order bounds, `scalar_from_bytes`, `element_from_bytes`, `identifier_new`) and have `Lawful` extend or supply it, leaving signing-protocol proof assumptions and runtime dispatch untouched.
- Restate `public_key_new`, `vss_new`, `commitments_new`, `share_new`, and `from_scalar` across `FrostGroup.lean`, `FrostApi.lean`, `FrostP256.lean`, `FrostRistretto.lean`, and `FrostEd25519.lean` (verifying aarch64's `admin/prove` copy as well), and confirm the final pinned theorems in `Axioms.lean` drop the unused SHA/MSM/AVX premises while keeping canonical decoding and error/composition statements intact.

## Required

- [FROST wire constructors](/quest/m4/verified/frost-wire-constructors.md) - lands `commitments_new` and `share_new` theorems

## Related

- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - lists outside-fact hypotheses beside pinned theorems

## Closes

- [#1656](https://github.com/kixel-ai/rind/issues/1656)
