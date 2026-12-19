# [XS] Link README's ML-KEM zeroing claim to the bridged local scrub theorem

## Goal

`README.md`'s `[wipe-proof]` reference (`README.md:1114`) links directly to an in-repo machine-checked Lean theorem stating ML-KEM-768's scratch and register scrubbing (`VerifiedScrubbed`), rather than to `proofs/Rind/X86_64/VgMlKem768Ct.lean`'s constant-time theorems.

Non-goals: linking outside `kixel-ai/rind` to upstream `pyca/verified-garbage`, or changing any proof statement in [the VG bridges](/proofs/README.md#verified-garbages-models).

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ use the checked registration from [the assembly bridge](https://github.com/kixel-ai/rind/pull/2011) and link to the in-repo bridged scrub theorem so all four README proof links stay inside `kixel-ai/rind` (rejected: linking upstream `KemScrub.lean#L89` now; dropping).

- Expose a direct in-repo Lean theorem for ML-KEM-768's `VerifiedScrubbed` property from the `.artifact.verified` proofs in `Rind/VgAudit/Artifacts/MlKem/X86_64.lean`, pinned in `Rind/X86_64/Axioms.lean`.
- Update `[wipe-proof]` in `README.md` (and `site/inputs.txt` if the link uses an anchor or line range, per `site/scripts/check.ts`) to point at that theorem.
- Run `just ci` (including the site link check) and `admin/ledger` to verify the link and pin pass.
