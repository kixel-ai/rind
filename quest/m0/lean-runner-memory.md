# [S] prove's lean job fits its hosted runner

## Goal

`prove`'s `lean` job (`.github/workflows/prove.yml`, `runs-on: ubuntu-24.04`) finishes on every push to main, nightly, and dispatch, without GitHub's hosted runner shutting down under it. Its peak memory and disk are measured, and what keeps it inside the runner's limits is set where it runs, not left to chance.

## Plan

- On 2026-11-29 and 2026-11-30 the job ended mid-build in at least six runs on main with `The runner has received a shutdown signal` and exit 143, for example [run 46317983150](https://github.com/kixel-ai/rind/actions/runs/46317983150) (`lean`, 20 minutes into `./.github/actions/prove`). The logs go quiet for 2 to 3 minutes before each, which suggests the runner ran out of memory (or disk, which gives the same signal), but no one has measured either. A public repository's `ubuntu-24.04` runner has 4 vCPUs and 16 GB.
- Measure first: log the job's memory and `df` over the run (for example a background `/proc/meminfo` and `df` sampler, or `systemd-run --scope` accounting), added only for `check: lean` or as a step in the `lean` job, since the `./.github/actions/prove` action also runs the HOL Light, cosim, and spec jobs, on a dispatched run (`gh workflow run prove --ref <branch> -f jobs='lean'`), starting the sampler before the push-only `Key` step, which runs `admin/prove key lean` (including the translation) before any cache lookup, and find which build step peaks: Mathlib's cache, Aeneas' translations, or rind's own modules.
- Then bound it at the cause: cap Lean's parallelism (`LEAN_NUM_THREADS`, or the concurrency control the pinned Lake accepts, per `lake build --help`) or `lean`'s per-process memory (`--memory`) for this job, free disk if disk is the cause, or split the heaviest modules, whichever the measurement points to, keeping the job inside its 90-minute timeout. The measurement must show the chosen control lowers the peak (fewer concurrent workers, or less disk). If no bound fits, put the choice under `## Waiting` for the maintainer: the runner policy keeps nightly and dispatched work on hosted runners, so a self-hosted runner needs a new decision.
- Verify with three dispatched `lean` runs that finish, at least one on a run that exercises the `Key` step (a push to main touching `prove.yml`'s paths, or a dispatch that reproduces `Key`'s `admin/prove key lean`), each logging its peak, and record the peak and the bound's headroom in the PR.

## Related

- [prove-artifact-cache](/quest/m0/prove-artifact-cache.md) - shares Aeneas's translations through fedora's cache, which hosted runners cannot reach, so it does not shrink this job
- [lean-4-36](/quest/m2/lean-4-36.md) - the toolchain bump re-checks every proof, the heaviest run this job will see
