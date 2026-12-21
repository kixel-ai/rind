# [M] Restore build comparisons on shared benchmark hosts

## Goal

The README and benchmark report show which libraries need a C compiler and the size of their stripped binaries. [The December refresh](https://github.com/kixel-ai/rind/pull/1941) retired the only dedicated host, so every remaining host skips `admin/build-cost` and the README lists every library as unmeasured.

## Plan

- Done: `admin/build-cost --shared` records each fixture's build tools, stripped size and crates with its commit, target and toolchain, and times no builds. `admin/bench-report collect` runs it on shared hosts, keeping noisy build times and all-core throughput out of their results, and reads a collection saved before build costs recorded their mode as a dedicated host's.
- Done: the renderer, README and site show build cost with and without times, tested both ways, and the funding evidence links to the report's build cost, citing the December 7 snapshot until a collection refreshes it.
- Run `admin/bench-report collect` on the report hosts, import the collection with `admin/bench-report render --from`, re-render, and then drop `docs/audit/funding.md`'s "until a collection refreshes it" line and its December 7 link.

## Waiting

- Maintainer (action): run the last Plan step, since it needs ssh access to the report hosts in `admin/bench-report`'s `HOSTS`, which agent sessions here lack. Check: `docs/benchmarks.md`'s build cost shows a measured table for at least one host, and the README lists no library as unmeasured.
