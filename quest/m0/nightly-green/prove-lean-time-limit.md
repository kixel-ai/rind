# [M] Measure strict Lean verification on public-async

## Goal

Confirm that strict Lean verification fits the shared runners on upstream `main`, that a matching push reuses the passing verdict, and that concurrent Lean work leaves public merge latency stable. Record the runs and results in [TESTING.md](/TESTING.md#public-async-canary).

## Plan

[The Lean workflow](https://github.com/kixel-ai/rind/pull/2157) restores strict checks and the release gate. Only upstream `main` can run this job on `public-async` and save a verdict. A branch dispatch uses a hosted runner. The local baseline on azure-x64 with shared Lake artifacts was 2h03m40s and 22.8 GiB peak process RSS with three replay workers, four build threads and four translations.

- After landing, use one full strict dispatch on `main` and a push with a matching Lean key. Verify fresh kernel replay and the compiled axiom audit on the dispatch, and an exact cache hit on the push.
- Record queue wait, wall time and peak process RSS, compare concurrent `public` merge latency with the canary baseline, and check the shared slice for contention or OOM kills. If needed, adjust the job limits or coordinate a `MemoryHigh` change in kixel-ai/dotfiles. Keep strict verification on every miss.

## Closes

- [#1595](https://github.com/kixel-ai/rind/issues/1595)

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
- [release-checks](/quest/m0/release-checks/README.md) - self-hosted release verification suite
