# [M] The weekly bench flags rind slowing against its own last run

## Goal

The weekly bench reports, and after a second run fails on, any rind row that slowed more than its noise allows against its last run before the slowdown on the same tier, even where rind stays ahead of every other library, so a self-regression on the weekly tiers surfaces within two weeks of landing instead of at the next report refresh. The weekly tiers are Linux x86_64 and aarch64 runners, so an Apple-only regression like [kixel-ai/rind#1676](https://github.com/kixel-ai/rind/issues/1676) still waits for a report refresh on the Apple hosts; this gate catches the same kind of slip wherever it also shows on Linux.

## Plan

- [kixel-ai/rind#1913](https://github.com/kixel-ai/rind/pull/1913) traced a 40% slowdown of `aes128-gcm/rind/32B` on Apple silicon to an unrelated SLH-DSA edit ([kixel-ai/rind#1615](https://github.com/kixel-ai/rind/pull/1615)) that changed LLVM's inlining. `admin/bench-report gate` only fails on gaps against other libraries, and rind stayed about 3.5× ahead of aws-lc-rs, so nothing flagged it; the report refresh found it a week later.
- Extend `admin/bench-report gate` to compare each rind row of the newest run and of the run before it against the same baseline, the run before both, judging a change against each run's own spread (as `swole bench`'s paired intervals do) rather than a fixed percentage. It reports a slowdown the newest run alone shows and fails only when both runs show it against that baseline, so a step that stays slow (10 → 14 → 14 ns) fails on its second week, while comparing adjacent runs would see it once and then never. The workflow downloads the two previous scheduled runs instead of one.
- Rows whose code changed on purpose need an explicit acknowledgement, such as a `benchmarks/gaps.toml`-style entry naming the PR, so the gate stays one-way.

## Waiting

- Maintainer: should the weekly bench gate on rind's own run-to-run slowdowns, not only on gaps to other libraries? It catches a self-regression on the weekly Linux tiers within two weeks (kixel-ai/rind#1676 was Apple-only, so it would have needed an Apple host in the weekly run), but the weekly runners' noise may make it flag layout jitter (kixel-ai/rind#1913 saw ±7% swings in aws-lc-rs's own rows from layout alone).
  - Add it, judged against each run's spread and failing on two consecutive runs (Recommended) - catches silent regressions while one noisy run cannot fail it
  - Report only, never fail - visible in the summary, no gate
  - Skip - keep catching these at report refreshes

## Related

- [Benchmarks say what load they ran under](/quest/m5/bench/load-aware-benchmarking.md) - measures the noise this gate would judge against
