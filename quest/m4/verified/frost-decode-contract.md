# [S] State FROST wire-decoding theorems over a decoding-only contract

## Goal

Split `FrostGroup.Lawful` into a decoding-only contract (plus a VSS-verification layer for `SigningShare::from_scalar`) and restate FROST's pure wire-decoding theorems (`public_key_new`, `vss_new`, `commitments_new`, `share_new`) over the decoding contract so they drop unused SHA and MSM CPU hypotheses, while `from_scalar` drops its unused hash premises (retaining the VSS `public_mul_sum` / `MsmRuns` contract its proof uses) and full signing proofs remain unchanged.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ extract a decoding-only contract so wire-decoding theorems carry only the hypotheses they use (rejected: closing because no `benchmarks/verified.toml` row changes).

- Currently `proofs/Rind/X86_64/FrostGroup.lean` (auto-copied to `Aarch64` by `admin/prove`) bundles hashing, MSM, and wire decoding into one `Lawful` structure, forcing pure wire-decoding theorems (`FrostP256`, `FrostRistretto`, `FrostEd25519`) to carry unused `Sha256Blocks` (excluding aarch64 CPUs without SHA-256 such as Raspberry Pi 4), `RunsSha512`, and `MsmRuns` (the MSM dispatch check and `Mcdt::enter`).
- Extract a base decoding contract (e.g. `DecodeLawful` holding `Rep`, `ScRep`, `elementLen`, `suite_ok`, order bounds, `scalar_from_bytes`, `element_from_bytes`, `identifier_new`) for `public_key_new`, `vss_new`, `commitments_new`, and `share_new`. Note that `FrostEd25519`'s `element_from_bytes` (`FrostEd25519.lean:277`) currently uses `Edwards25519.MulAvx2` for the subgroup check, so Ed25519 decoding retains `MulAvx2` unless that lemma is reproved without it (do not promise dropping `MulAvx2` on Ed25519 without changing `element_from_bytes`).
- Keep `SigningShare::from_scalar` on a VSS-verification contract (extending `DecodeLawful` with `public_mul_sum` / `mul_base` as needed for Appendix C.2's `vss_verify`), so `from_scalar` drops unused hash premises (`Sha256Blocks`, `RunsSha512`) while keeping `MsmRuns` where `FrostRistretto`'s `public_mul_sum` proof requires it. Have `Lawful` extend or supply both contracts so signing-protocol proof assumptions and runtime dispatch stay untouched.
- Restate `public_key_new`, `vss_new`, `commitments_new`, `share_new`, and `from_scalar` across `FrostGroup.lean`, `FrostApi.lean`, `FrostP256.lean`, `FrostRistretto.lean`, and `FrostEd25519.lean` (verifying aarch64's `admin/prove` copy as well), and confirm the final pinned theorems in `Axioms.lean` drop the unused SHA and MSM premises while keeping canonical decoding and error/composition statements intact.

## Related

- FROST wire constructors ([kixel-ai/rind#1646](https://github.com/kixel-ai/rind/pull/1646)) - landed `commitments_new` and `share_new` theorems
- [No pinned theorem rests on hypotheses that cannot hold together](/quest/m4/verified/hypothesis-witnesses.md) - lists outside-fact hypotheses beside pinned theorems

## Closes

- [#1656](https://github.com/kixel-ai/rind/issues/1656)
