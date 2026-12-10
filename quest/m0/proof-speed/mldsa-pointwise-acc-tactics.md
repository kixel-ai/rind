# [L] Prove the ML-DSA pointwise accumulate loops by invariant

## Goal

Cut the single-proof runtime of `mldsa_pointwise_acc_l4`, `mldsa_pointwise_acc_l5`, and `mldsa_pointwise_acc_l7` on `x86_64` and `aarch64` in `proofs/hol-light/` so they no longer dominate full strict `hol-light-x86_64` and `hol-light-aarch64` wall time after parallelization, keeping identical theorem statements, checked object bytes, and zero new axioms.

Non-goals: weakening the proven specifications (including keeping the no-disjointness guarantee from `UPSTREAM.md`), changing the underlying assembly routines, or bypassing HOL Light kernel checking.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`):

- ✅ Place in `m0` alongside [hol-light-parallel](/quest/m0/proof-speed/hol-light-parallel.md) so full strict `prove.yml` and release-gate runs are fast even on cache misses (rejected: leaving the 60 to 76 minute single-proof floor untouched and relying only on per-proof caching).

Decided 2026-12-09 (maintainer, [kixel-ai/rind#1713](https://github.com/kixel-ai/rind/pull/1713#issuecomment-7573619378)):

- ✅ Land #1713's tactic-only speedup on its own and do the loop-invariant rewrite of the six proofs here (rejected: keeping #1713 open for the rewrite, which would hold a verified speedup behind many blind 2-hour hosted runs).

Where it stands after [kixel-ai/rind#1713](https://github.com/kixel-ai/rind/pull/1713), which drops each input block's assumption once the loop has read it and abbreviates stored output blocks while stepping (`proofs/hol-light/common/mldsa_pointwise_acc.ml`), measured on hosted `ubuntu-24.04` in [run 48445378113](https://github.com/kixel-ai/rind/actions/runs/48445378113), whose logs print each phase:

- `x86_64/mldsa_pointwise_acc_l7`: 1,434 s (was 4,564 s): 884 s stepping, 13 s of tactics after it, about 490 s replaying the justifications. `l5` 684 s, `l4` 458 s. The next-slowest x86_64 proof takes 641 s.
- `aarch64/mldsa_pointwise_acc_l7`: 1,662 s (was 3,629 s): 821 s stepping, 19 s of tactics after it, about 815 s replaying justifications. `l5` 790 s, `l4` 524 s. The next-slowest aarch64 proof takes 387 s.

Both remaining costs scale with the unrolled steps (1,413 to 2,215) times the state assumptions each step re-derives, so what is left is structural: symbolically execute one loop iteration instead of 16.

1. Prove each routine with `ENSURES_WHILE_UP_TAC` over its 16 iterations (x86_64: `eax` counts 0 to 16; aarch64: `x3` counts 64 down by 4), with an invariant stating the pointers advanced by `64 * i`, the constant registers, and that the first `16 * i` output coefficients meet the postcondition's congruence and bound, generalizing the per-coefficient `prove_pair` reasoning over `i`.
2. Keep the theorem statements byte-for-byte and `Hol_lib.check_axioms ()` passing; keep the no-disjointness guarantee (the inputs are only read).
3. Validate with dispatched hosted `hol-light-x86_64` and `hol-light-aarch64` runs, recording before/after per-proof times, and update `.github/workflows/prove.yml`'s timing comments and timeouts.

## Related

- [hol-light-parallel](/quest/m0/proof-speed/hol-light-parallel.md) - parallelizes the proofs across cores so `l7` is the sole long pole
- [hol-light-to-lean](/quest/m5/verified/hol-light-to-lean.md) - longer-term migration of HOL Light proofs to Lean
