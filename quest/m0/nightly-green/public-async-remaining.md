# [S] Measure the remaining public-async jobs on main and tune timeouts

## Goal

Verify that each job in the [hosted baseline](/TESTING.md#hosted-baseline-for-the-second-public-async-rollout) completes on `public-async` on upstream `main`. Report before-and-after durations and any jobs that must stay hosted.

## Plan

[The routing PR](https://github.com/kixel-ai/rind/pull/2156) sets initial limits from hosted runs. Only upstream `main` is allowed to use these runners, so the first measurements require that PR to land.

- Inspect the next `main` runs of `check`, `miri`, `x86-cpu`, `coverage`, `build` and `fuzz`. Dispatch any missing runs on `main`. Confirm runner labels and completion for every switched matrix row. Keep branches, forks, non-x86 hosts, non-Nix jobs, measurements and releases hosted.
- Verify Intel SDE in the `kx-async` container for CPU scan and tests, native x86 coverage and fuzz replay. If the container denies a required privilege, keep the affected jobs hosted and document why.
- Add results to TESTING.md. Size each job's single `timeout-minutes` for the slower of hosted and contended `public-async` runs, excluding queue wait, as in [the canary](https://github.com/kixel-ai/rind/pull/2133).

## Closes

- [#1863](https://github.com/kixel-ai/rind/issues/1863)

## Related

- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - unifying scheduled workflows later requires adding `nightly.yml@refs/heads/main` to `kixel-ai/dotfiles`' `nixos/modules/ci-public-workflows.nix` if it routes onto `public-async`
