# [S] Unify the two Lean bridges between verified-garbage and Vale AES-GCM specs

## Goal

Keep one Lean module proving pyca/verified-garbage's AES-GCM spec equals Vale's for all key sizes, used by both `Rind/Aarch64/VgAesGcm.lean` and `Rind/X86_64/VgAesGcm.lean`, deleting the duplicate bridge and any vendored VG model roots only it needs.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ consolidate the duplicate AES-GCM spec-equality bridges into one module covering all key sizes (rejected: keeping both bridges while nothing imports both).

- `proofs/Rind/VgGcm.lean` (from PR [#1461](https://github.com/kixel-ai/rind/pull/1461), used by `Rind/Aarch64/VgAesGcm.lean`) proves VG's `Spec.Gcm` equals Vale's `gcmEncrypt`/`gcmDecrypt` for AES-192 via SP 800-38D Algorithm 1. `proofs/Rind/VgAesGcm.lean` (from PR [#1525](https://github.com/kixel-ai/rind/pull/1525), used by `Rind/X86_64/VgAesGcm.lean`) proves the same spec equality for every key size through VG's `Proof.Gcm.Poly` and s2n-bignum's GHASH.
- Both declare colliding names (`ofBytes_eq`, `aesWith_eq`, etc.) in namespace `rind.vale.vg` and double the proof surface a VG re-pin must maintain.
- Consolidate only the pure spec equality (keeping architecture-specific byte, dispatch, and constant-time contracts separate). Pick whichever single bridge covers 128-, 192-, and 256-bit keys without adding axioms at the pinned VG revision, update both `Rind/Aarch64/VgAesGcm.lean` and `Rind/X86_64/VgAesGcm.lean` to use it, delete the other bridge file, and prune any `admin/import-vg-models` ROOTS (such as `VerifiedGarbage.Proof.Gcm.Poly`) only after confirming no other proof imports their transitive modules.
- Verify both architecture targets, a joint import check (no colliding declarations in `rind.vale.vg`), `admin/ledger check`, and kernel replay (`admin/prove lean`).

## Required

- [AES-GCM x86 VAES](/quest/m4/verified/aes-gcm-x86-vaes.md) - claimed by PR [#1525](https://github.com/kixel-ai/rind/pull/1525), which introduces `proofs/Rind/VgAesGcm.lean` and `proofs/Rind/X86_64/VgAesGcm.lean` (if PR #1525 instead reuses `VgGcm.lean` directly, delete this quest)

## Related

- [VG bridge from checked](/quest/m4/verified/vg-proofs/bridge-from-checked.md) - builds on the shared VG AES-GCM spec bridge

## Closes

- [#1677](https://github.com/kixel-ai/rind/issues/1677)
