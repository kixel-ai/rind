# [S] Enable remote quest.toml task-cache reuse on the merge queue

## Goal

`.github/workflows/queue-build.yml` reuses trusted remote `quest test` passes uploaded only by protected post-landing CI runs (`main`, `nightly`, `stable` via OIDC) or an outer trusted queue runner, cutting merge-queue wall time without trusting passes written by developer or agent hosts.

Non-goals: allowing developer or agent hosts to upload cache passes that skip merge-queue checks; widening `CHECK_QUEUE=1`'s check set.

## Plan

Split from [quest-task-cache](/quest/m0/quest-task-cache.md) on 2026-12-10 (`/quest-plan` backlog audit) so Phase 1 (authoring `quest.toml` for local disk reruns) lands immediately without waiting on upstream `kixel-ai/quest`.

- Bump the `quest` flake input once `kixel-ai/quest`'s `quest/m0/ci/task-cache-remote.md` lands.
- Wire `.github/workflows/queue-build.yml` to read trusted remote passes (using `--no-local-cache` where local runner disk is not isolated from unreviewed code, and enabling remote uploads only under protected OIDC or isolated outer queue-runner credentials).
- Keep native `rs` test passes either keyed on the exercised CPU capability set (matching [release-checks-speed](/quest/m1/release-checks-speed.md)) or host-local (`--no-remote-cache`) so a Zen 3 pass can never satisfy a Zen 5 run.
- Measure before and after merge-queue wall time and cache hit rate across queue runs and record the numbers in the PR.

## Waiting

- kixel-ai/quest: `quest/m0/ci/task-cache-remote.md` lands (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/task-cache-remote.md` returns 404), shipping cross-host remote task caching with OIDC/trusted-upload boundaries.

## Required

- [Adopt quest.toml task caching for local checks](/quest/m0/quest-task-cache.md) - authors root `quest.toml` and validates task selection and local digests

## Related

- [rind's release checks run in about 20 minutes on our runners](/quest/m1/release-checks-speed.md) - defines CPU-capability cache keying for native `rind` suites
