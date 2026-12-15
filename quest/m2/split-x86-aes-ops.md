# [M] Extract shared x86_64 AES, CTR, and GHASH leaves below X86_64 and X86_64.Aes

## Goal

Extract x86_64 `aes`, `aes_nohw`, `aes_ctr`, `ghash_nohw`, and `generic::ctr` leaves into one shared lower Aeneas translation below `X86_64` and `X86_64.Aes` (analogous to `Sha256x8Ops`) so low-level AES/CTR/GHASH edits keep curves and ChaCha20 cached in warm Lake builds without duplicating declarations or weakening quote checks.

Non-goals: duplicating declarations inside `X86_64.Aes`, changing proven Rust semantics or public proof statements, or relaxing quote/translation checks.

## Plan

- Follow [kixel-ai/rind#2065](https://github.com/kixel-ai/rind/pull/2065) ([split-aeneas-extractions](/quest/m2/split-aeneas-extractions.md)), which left `x86_aes`, `aes_nohw`, `aes_ctr`, `ghash_nohw`, and `generic::ctr` in `X86_64.Funs` because quote-checked CBC and composed GCM loop models needed them below `X86_64.Aes.Funs`.
- Inventory every importer and shared declaration reaching those five leaves on x86_64, then follow `Sha256x8Ops`'s ownership pattern ([kixel-ai/rind#1524](https://github.com/kixel-ai/rind/pull/1524)): extract them into one shared lower translation imported directly by those models and `X86_64.Aes`, keeping public proof statements unchanged and avoiding duplicate declarations.
- Update `admin/prove`, `admin/lean-translations`, and `admin/lean-translations-test`, preserving every quote check and deduplication guard.
- On a warm Lake build with the same toolchain, measure a one-line low-level Rust edit in AES/CTR/GHASH before and after, recording rebuilt module names, CPU seconds, and wall time to confirm affected CBC/GCM/AES proofs rebuild while curve and ChaCha20 families stay cached.

## Required

- [Split charon/aeneas Funs.lean per algorithm family, parallelize, and cache](/quest/m2/split-aeneas-extractions.md) - isolates mid-level `X86_64.Aes` and `X86_64.ChaCha20` before moving the shared lower leaves out of `X86_64.Funs`

## Closes

- [#2072](https://github.com/kixel-ai/rind/issues/2072)
