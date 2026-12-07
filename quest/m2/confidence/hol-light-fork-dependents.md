# [XS] Rerun dependent proofs in hol_light_fork for fork-changed routines

## Goal

Extend `admin/prove`'s `hol_light_fork` to discover reverse-transitive `.native` dependents from the pinned s2n-bignum Makefile and rerun their `.correct` targets (or fail closed until supported), verified on an isolated routine and on direct and transitive dependents.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ track this soundness guard for `hol_light_fork` (rejected: closing as speculative until a second fork edit touches a composed routine).

- `hol_light_fork` (introduced in [kixel-ai/rind#1436](https://github.com/kixel-ai/rind/pull/1436)) currently reruns only the `.correct` proof named after each routine listed as changed in `thirdparty/s2n-bignum/RIND.md`. Proofs that compose that routine's theorem (listed as `.native` prerequisites in s2n-bignum's Makefile, such as `p256/p256_montjscalarmul.native: p256/p256_montjadd.native`) are skipped.
- Although `mlkem_reduce` has no downstream `.native` dependents, a future fork edit to a composed routine would leave downstream theorems and the Lean axioms citing them unchecked against the edited code.
- Parse the pinned s2n-bignum Makefile's `.native` prerequisite graph in `admin/prove` so `hol_light_fork` computes the reverse-transitive closure of `.correct` targets for every fork-changed routine (failing closed if a listed routine cannot be mapped or its graph cannot be resolved), and log the added dependent `.correct` targets.
- Add a fast unit/script test covering an isolated routine (`mlkem_reduce`), a direct dependent, and a transitive dependent, without forcing an unconditional full upstream proof rerun.

## Waiting

- kixel-ai/rind: PR [#1436](https://github.com/kixel-ai/rind/pull/1436) merges so `hol_light_fork` exists in `admin/prove` on `main`; check with `gh pr view 1436 -R kixel-ai/rind --json state`.

## Closes

- [#1670](https://github.com/kixel-ai/rind/issues/1670)
