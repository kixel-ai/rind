# [XS] Rerun dependent proofs in hol_light_fork for fork-changed routines

## Goal

Extend `admin/prove`'s `hol_light_fork` to discover reverse-transitive dependent `.correct` targets from both the pinned s2n-bignum Makefile's `.native` prerequisites and the HOL Light proof files' `needs`/`loadt` imports (or fail closed when a proof import exposes a dependency missing from the Makefile), verified on an isolated routine, a Makefile-listed dependent, a transitive dependent, and a proof-import-only dependent.

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ track this soundness guard for `hol_light_fork` (rejected: closing as speculative until a second fork edit touches a composed routine).

- `hol_light_fork` (introduced in [kixel-ai/rind#1436](https://github.com/kixel-ai/rind/pull/1436)) currently reruns only the `.correct` proof named after each routine listed as changed in `thirdparty/s2n-bignum/RIND.md`. Proofs that compose that routine's theorem are skipped.
- The pinned s2n-bignum Makefile's `.native` prerequisites alone are incomplete: for example, `thirdparty/s2n-bignum/x86/Makefile` lists `p521/bignum_mod_n521_9.native` for `p521/p521_jscalarmul_alt.native` but omits `bignum_mod_p521_9`, which `x86/proofs/p521_jscalarmul_alt.ml` loads via `needs "x86/proofs/bignum_mod_p521_9.ml";;` and uses in `BIGNUM_MOD_P521_9_CORRECT`.
- Although `mlkem_reduce` has no downstream dependents, a future fork edit to a composed routine would leave downstream theorems and the Lean axioms citing them unchecked against the edited code.
- Combine the pinned Makefile's `.native` prerequisite edges with the HOL Light `.ml` proof files' `needs`/`loadt` imports in `admin/prove` so `hol_light_fork` computes the reverse-transitive closure of `.correct` targets for every fork-changed routine (failing closed if a listed routine cannot be mapped or if a proof import exposes an unresolvable dependency), and log the added dependent `.correct` targets.
- Add a fast unit/script test covering an isolated routine (`mlkem_reduce`), a direct Makefile dependent, a transitive dependent, and a proof-import-only dependent (such as `bignum_mod_p521_9` -> `p521_jscalarmul_alt`), without forcing an unconditional full upstream proof rerun.

## Waiting

- kixel-ai/rind: PR [#1436](https://github.com/kixel-ai/rind/pull/1436) merges so `hol_light_fork` exists in `admin/prove` on `main`; check with `gh pr view 1436 -R kixel-ai/rind --json state`.

## Closes

- [#1670](https://github.com/kixel-ai/rind/issues/1670)
