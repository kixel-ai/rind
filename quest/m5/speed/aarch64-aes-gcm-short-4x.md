# [M] Unroll aarch64 AES-GCM short() four blocks at a time

## Goal

Unroll aarch64's one-pass AES-GCM `short()` path four blocks at a time (interleaving AES rounds and 4-way PMULL without per-block reduction branching) to speed up 64 B-240 B seals and 64 B-496 B opens on Apple silicon and Neoverse while preserving the Lean proof of `short()`.

Non-goals: modifying the stitched s2n-bignum bulk kernels or regressing the <= 32 B fast path.

## Plan

Decided 2026-12-09 (maintainer, `/quest-plan`):
- ✅ Unroll aarch64 `short()` four blocks at a time for 64 B-240 B seals and 64 B-496 B opens (rejected: Drop).
- ✅ Keep Lean proofs green in the same PR so `aes{128,256}-gcm/*` never loses its `✓` in `docs/benchmarks.md` (rejected: land speed first and defer Lean proofs to m4).

Decided 2026-12-13 (afk, /quest-afk):
- Specialize four GHASH steps at the current power after AAD. The lengths block stays in the count. With 13 B AAD, 64 B needs one reduction and 128 B starts a new group after one message block.
- Keep the 15/31 limits pending measurements on Neoverse N2. The Apple M5 Pro and Neoverse V3 both favored the four-block path at the current limits in forced-path comparisons.

- Keep opens under 64 B on the scalar `chunks_mut` loop. The split tail alone regressed repeated 32 B opens. The scalar and four-way specializations share the block operation and call directly from the inlined dispatch.

Remaining work in [the draft](https://github.com/kixel-ai/rind/pull/1971):
- Judge Apple opens with independently restored batches, repeated copy plus open and alternating valid tags alongside the [sensitive per-call sampler](https://github.com/kixel-ai/swole/issues/376). The draft records paired M5 Pro and V3 results across the seven sizes.
- Check both four-way and eight-way stitched crossovers on N2. Recheck the Apple crossovers if the limits change.
- Run the full `admin/prove lean` suite and local CI before review.

## Waiting

- Hardware: a Neoverse N2 host for paired crossover measurements. The available Azure ARM host reports Neoverse V3 and the hosted benchmark workflow cannot pair forced thresholds on one runner.

## Related

- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md) - cuts fixed per-call dispatch overhead above `short()`
