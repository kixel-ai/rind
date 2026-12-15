# [S] Measure the public-async canary on main and size its timeouts

## Goal

Confirm that `lints` and `prove` complete reliably on `public-async` without slowing the `public` merge queue. Size each switched job's timeout from measured durations. Keep the remaining migrations gated until this passes.

## Plan

[The routing PR](https://github.com/kixel-ai/rind/pull/2002) moves `powerset` and the Nix-backed x86_64 Linux proof jobs to `public-async` only on upstream `main`, the only ref the runner group allows. Branches and forks stay hosted. This is the first phase of the [maintainer's rollout](https://github.com/kixel-ai/rind/issues/1863).

- Collect the [lint](https://github.com/kixel-ai/rind/actions/runs/49470909612) and [proof](https://github.com/kixel-ai/rind/actions/runs/49470909634) dispatches on `main`. Report the lint result to the dotfiles `public-async-slots` quest.
- [The first push sample](/TESTING.md#public-async-canary) exposed a missing Bash interpreter in x86 cosimulation. Verify the fixed probe on a new push and use a full scheduled run or unscoped dispatch on `main` for uncached timings. Check [proof concurrency](https://github.com/kixel-ai/rind/issues/2032) before attributing memory pressure to one job.
- Compare queue wait, wall time, peak memory, timeouts and lost runners. Check the aggregate `async.slice` peak against its 32 GiB MemoryHigh across six slots. GitHub job timestamps give wait and runtime, not peak memory. In the [hosted lint baseline](https://github.com/kixel-ai/rind/actions/runs/49236057197), powerset queued 2 s and ran 5m53s. In the [hosted proof baseline](https://github.com/kixel-ai/rind/actions/runs/49234489183), switched jobs queued 2–3 s, bytes failed after 87m18s and x86 VG timed out after 90m20s. Successful jobs ranged from 18 s (keys) to 46m39s (HOL Light armv7).
- Compare `public` queue latency during proofs against [41 s](https://github.com/kixel-ai/rind/actions/runs/49422655743), [83 s](https://github.com/kixel-ai/rind/actions/runs/49377018289) and [59 s](https://github.com/kixel-ai/rind/actions/runs/49374748542) x86 builds with 1, 1 and 52 s queue waits respectively. Account for the build diff.
- Verify Intel SDE in the NixOS container. If it needs a denied privilege, keep x86 VG hosted and document why. Check the first scheduled x86 VG run after [the cosimulation changes](https://github.com/kixel-ai/rind/pull/2013) land, recording time, peak memory and case counts. Keep ARM, non-Nix jobs and branch fallback intact. Update workflow comments and TESTING.md with results.

## Waiting

- kixel-ai/rind: the first scheduled `prove.yml` run on main with the x86 executor fix and GNU time in the VG shell completes. Check its x86 VG log for SDE, maximum RSS and case counts.

## Related

- [Rind rollout](https://github.com/kixel-ai/rind/issues/1863) - closed by [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md)
- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - restores Lean after validation
- [proof-speed](/quest/m0/proof-speed/README.md) - measures proof jobs after Lean returns
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - needs its own allowlist entry if calling these jobs
