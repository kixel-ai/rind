# [S] Verify Check and x86-cpu on public-async after the setup fixes

## Goal

Finish the [second rollout](/TESTING.md#second-public-async-rollout) with passing wall times for Check and all 16 full CPU models on Azure.

## Plan

Use fresh upstream `main` runs of `check.yml` and `x86-cpu.yml` containing [the fixes](https://github.com/kixel-ai/rind/pull/2166). Dispatch either missing run on `main`. Verify Check reaches the nightly tasks and the archived spec tests pass under SDE. Record completion minus start time in TESTING.md and size each shared limit for the slower of hosted and contended public-async execution.

## Waiting

- GitHub Actions: Only upstream `main` uses public-async. Check and x86-cpu need new runs after the fixes land. Retrying the old runs would test the old revision.

## Closes

- [#1863](https://github.com/kixel-ai/rind/issues/1863)

## Related

- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - unifying scheduled workflows later requires adding `nightly.yml@refs/heads/main` to `kixel-ai/dotfiles`' `nixos/modules/ci-public-workflows.nix` if it routes onto `public-async`
