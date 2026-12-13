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

Remaining work in [the draft](https://github.com/kixel-ai/rind/pull/1971):
- Resolve the Apple AES-128 open regression. Paired runs on two builds showed a 34–37% slowdown at 128 B despite faster seals. Check 32 B opens too. The second build separated whole and partial tails, which recovered 32 B seal performance.
- Recheck the final code with paired `swole bench` on 32B, quic-32B, quic-64B, quic-128B, quic-256B, quic-512B and 1350B. Check both four-way and eight-way stitched crossovers on N2 and Apple silicon, and keep the direct call from `AesGcm::seal` to `short`.
- Keep the hand model and quotes in sync. Run `admin/prove lean`, `admin/ct-qemu`, ctgrind, `kernels_match_composed` and `counter_wraps` on the final implementation.

## Waiting

- Hardware: a Neoverse N2 host for paired crossover measurements. The available Azure ARM host reports Neoverse V3 and the hosted benchmark workflow cannot pair forced thresholds on one runner.

## Related

- [Specialize aead::Key Ops dispatch by CPU tier and key size](/quest/m5/speed/aead-key-ops-specialization.md) - cuts fixed per-call dispatch overhead above `short()`
