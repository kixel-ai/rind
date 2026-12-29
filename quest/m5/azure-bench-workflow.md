# [M] Verify weekly benchmark repeatability on the async runners

## Goal

Confirm that upstream main's 64-bit timings are repeatable under concurrent
CI load and do not slow the merge queue. Update tier decisions from observed
results and verify the first scheduled comparison.

## Plan

- [Runner routing](https://github.com/kixel-ai/rind/pull/3117) moves the five regular and four dispatch-only x86_64 rows to `public-async` and three aarch64 rows to `public-async-arm64`. Check the actual runners and recorded CPUs against Xeon 6973P-C and Cobalt 200. The x86_64 label can also select desktop.
- Verify that the 64-bit jobs use `bench-native` without apt, rustup or cargo install. Measure full scheduled durations including all paired comparisons before tightening the six-hour default. Self-hosted dispatches allow 32 minutes. The [hosted baseline](https://github.com/kixel-ai/rind/actions/runs/51984721209) took up to 15m57s per timing row.
- After merging to `main`, dispatch `bench.yml` twice on `main`, download both runs' `bench-*` artifacts, and run `admin/bench-report gate <second> --previous <first>` directly (since `bench.yml`'s `gate` job runs only on `github.event_name == 'schedule'` and compares only against the previous scheduled run), then observe the next scheduled run to confirm:
  - Ratio repeatability under concurrent matrix and `azure-ci`/`azure-arm` CI/agent load (`async.slice` `CPUWeight=20`) without spurious >10% gate failures.
  - `public` and `public-linux-arm64` merge-queue latency during concurrent `bench.yml` runs.
  - Any `benchmarks/gaps.toml` tier entries that close or open once x86_64 runs consistently on Intel Xeon 6973P-C (such as the AMD EPYC-only `aes*-kw-unwrap` gap) and aarch64 runs consistently on Cobalt 200.

## Related

- [Fix /benchmarks CPU-tiers regression, retired-tier weekly gate, bench-native cache, and runner pin](/quest/m0/bench-weekly-gate-and-site-fixes.md) - pins x86_64 weekly rows to `azure-x64` and skips retired tiers in `--previous` gate artifacts
- [Drop armv7 assembly, AArch32 HOL Light proofs, and armv7/Android ARM runtime CI](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) - removes the `armv7` rows from `bench.yml`
- [Second public-async rollout](https://github.com/kixel-ai/rind/blob/6b95129a824d40625fd767356ea3741b01730260/TESTING.md#second-public-async-rollout) - results for the other Nix-backed x86_64 workflows
