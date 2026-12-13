# [XS] Link README's ML-KEM zeroing claim to the bridged local scrub theorem

## Goal

`README.md`'s `[wipe-proof]` reference (`README.md:1114`) links directly to an in-repo machine-checked Lean theorem stating ML-KEM-768's scratch and register scrubbing (`VerifiedScrubbed`), rather than to `proofs/Rind/X86_64/VgMlKem768Ct.lean`'s constant-time axioms that only mention scrubbing in a doc comment.

Non-goals: linking outside `kixel-ai/rind` to upstream `pyca/verified-garbage`, or changing any proof statement in `bridge-from-checked.md`.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ wait for [bridge-from-checked](/quest/m1/vg-proofs/bridge-from-checked.md) and link to the in-repo bridged scrub theorem so all four README proof links stay inside `kixel-ai/rind` (rejected: linking upstream `KemScrub.lean#L89` now; dropping).

- Once [bridge-from-checked](/quest/m1/vg-proofs/bridge-from-checked.md) lands with checked vendored VG `VerifiedScrubbed` artifacts in `proofs/`, expose a direct in-repo Lean `theorem` for ML-KEM-768's `VerifiedScrubbed` property (if `bridge-from-checked` exported only `ConstantTime`), pinned in `Rind/X86_64/Axioms.lean`.
- Update `[wipe-proof]` in `README.md` (and `site/inputs.txt` if the link uses an anchor or line range, per `site/scripts/check.ts`) to point at that theorem.
- Run `just ci` (including the site link check) and `admin/ledger` to verify the link and pin pass.

## Required

- [Bridge VG claims directly from checked vendored theorems](/quest/m1/vg-proofs/bridge-from-checked.md) - provides checked vendored VG `VerifiedScrubbed` artifacts in `proofs/`
