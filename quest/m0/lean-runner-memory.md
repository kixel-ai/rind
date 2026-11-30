# [S] prove's lean job fits its hosted runner

## Goal

`prove`'s `lean` job (`.github/workflows/prove.yml`, `runs-on: ubuntu-24.04`) finishes on every push to main, nightly, and dispatch, without GitHub's hosted runner shutting down under it. Its peak memory is measured, and what keeps it under the runner's memory is set where it runs, not left to chance.

## Plan

- On 2026-11-29 and 2026-11-30 the job ended mid-build in at least six runs on main with `The runner has received a shutdown signal` and exit 143, for example [run 46317983150](https://github.com/kixel-ai/rind/actions/runs/46317983150) (`lean`, 20 minutes into `./.github/actions/prove`). The logs go quiet for 2 to 3 minutes before each, which suggests the runner ran out of memory, but no one has measured it. A public repository's `ubuntu-24.04` runner has 4 vCPUs and 16 GB.
- Measure first: log the job's memory over the run (for example a background `free -m` or `/proc/meminfo` sampler in the prove action, or `systemd-run --scope` accounting), on a dispatched run (`gh workflow run prove --ref <branch> -f jobs='lean'`), and find which build step peaks: Mathlib's cache, Aeneas' translations, or rind's own modules.
- Then bound it at the cause: cap Lake's or Lean's parallelism (`lake build -j` / `LEAN_NUM_THREADS`) or `lean`'s per-process memory (`--memory`) for this job, or split the heaviest modules, whichever the measurement points to, keeping the job inside its 90-minute timeout. Moving the job onto a self-hosted runner is the fallback only if no bound fits: prove runs after merge, which a public repository may run on hosted runners.
- Verify with three dispatched `lean` runs that finish, each logging its peak, and record the peak and the bound's headroom in the PR.

## Related

- [prove-artifact-cache](/quest/m0/prove-artifact-cache.md) - restores built proofs, which shrinks what this job builds
- [lean-4-36](/quest/m2/lean-4-36.md) - the toolchain bump re-checks every proof, the heaviest run this job will see
