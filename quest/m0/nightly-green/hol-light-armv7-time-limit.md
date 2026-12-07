# [XS] Raise prove.yml's hol-light-armv7 timeout to match its measured runtime

## Goal

`.github/workflows/prove.yml`'s `hol-light-armv7` job completes reliably with headroom as the remaining armv7 HOL Light proofs land, with its timing comment updated to observed durations.

Non-goals: sharding `hol-light-armv7` across multiple jobs or changing which proofs run.

## Plan

Planned with the maintainer on 2026-12-06 (`/quest-import`): ✅ keep `hol-light-armv7` as a single job and raise `timeout-minutes` from 75 to 150 (rejected: splitting `hol-light-armv7` into two balanced shards, which would duplicate ~12 minutes of cold Nix/HOL Light setup and complicate cache keys without reducing `prove.yml`'s overall wall time, already dominated by `hol-light-x86_64`'s ~230 minutes).

- On `main` ([run 47686764864](https://github.com/kixel-ai/rind/actions/runs/47686764864), 2026-12-06, head `43d7717`), `hol-light-armv7` ran 65 minutes 12 seconds against `timeout-minutes: 75` (~12 minutes setup plus 2,938 s of proofs, led by `x25519_neon` at 718 s, `sha256_armv4` at 581 s, `sha512_armv4` at 329 s, and `bsaes_ctr32` at 295 s), while `.github/workflows/prove.yml`'s comment still describes a 34-minute job (56 minutes on a slow runner).
- Open armv7 HOL Light PRs (`sha1_armv4` in [kixel-ai/rind#1458](https://github.com/kixel-ai/rind/pull/1458) at ~184 s, plus `keccak`, `rsa-montgomery`, `nist-curves`, and `mlkem768`) will push a slow runner past 75 minutes and turn nightly `prove.yml` red.
- Update `.github/workflows/prove.yml`'s `hol-light-armv7` job to `timeout-minutes: 150` (matching the same single-job approach as `hol-light-aarch64` at 210 and `hol-light-x86_64` at 300, leaving room for 1.65x runner spread plus the remaining armv7 proofs) and refresh the timing comment above the job with the observed timings.

## Closes

- [#1630](https://github.com/kixel-ai/rind/issues/1630)

## Related

- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - hosted `prove.yml` `lean` job time and memory limits
