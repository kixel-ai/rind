# [M] Verify weekly benchmark repeatability on the async runners

## Goal

Confirm that upstream main's 64-bit timings are repeatable under concurrent
CI load and do not slow the merge queue. Update tier decisions from observed
results and verify the first scheduled comparison.

## Plan

- Check that the five regular and four dispatch-only x86_64 rows run on `azure-x64` in `public-async` and the three aarch64 rows on `public-async-arm64`. Verify that the recorded CPUs are Xeon 6973P-C and Cobalt 200, respectively.
- Verify that the 64-bit jobs use `bench-native` without apt, rustup or cargo install. Measure full scheduled durations including all paired comparisons before tightening the six-hour default. Self-hosted dispatches allow 32 minutes. The [hosted baseline](https://github.com/kixel-ai/rind/actions/runs/51984721209) took up to 15m57s per timing row.
- After merging to `main`, dispatch `bench.yml` twice on `main`, download both runs' `bench-*` artifacts, and run `admin/bench-report gate <second> --previous <first>` directly (since `bench.yml`'s `gate` job runs only on `github.event_name == 'schedule'` and compares only against the previous scheduled run), then observe the next scheduled run to confirm:
  - Ratio repeatability under concurrent matrix and `azure-ci`/`azure-arm` CI/agent load (`async.slice` `CPUWeight=20`) without spurious >10% gate failures.
  - `public` and `public-linux-arm64` merge-queue latency during concurrent `bench.yml` runs.
  - Any `benchmarks/gaps.toml` tier entries that close or open once x86_64 runs consistently on Intel Xeon 6973P-C (such as the AMD EPYC-only `aes*-kw-unwrap` gap) and aarch64 runs consistently on Cobalt 200.

### Results

Both dispatches ran on `main` and used the full matrix. `main` advanced between
the dispatches, so the paired artifacts have different commits.

### Dispatch 1

- [Run 52942019772](https://github.com/kixel-ai/rind/actions/runs/52942019772)
  measured `e4d1cc8644e968ea563f6b54e9e642e71c92b422` from 09:44:44 to
  10:57:22 UTC. It was cancelled when the native x86_64 and generic portable
  rows reached the 32-minute timeout.
- `instructions` took 10m25s. The completed timing rows took 2m26s
  (`no-avx512`), 4m00s (aarch64 `no-sha3`), 4m14s (`no-ifma`), 6m11s
  (`no-aes`), 7m47s (`no-avx`), 8m59s (`no-adx`), 10m42s (aarch64 portable),
  13m01s (aarch64 native), 15m13s (`no-ssse3`), and 30m53s (x86_64
  portable). Native x86_64 and generic portable each ran for 32m18s and did
  not upload timing artifacts.

### Dispatch 2

- [Run 52952155898](https://github.com/kixel-ai/rind/actions/runs/52952155898)
  measured `3241b6119621d3a937cf0b67b62b072dd9a2b1ff` from 10:57:49 to
  11:59:49 UTC. It was cancelled when native x86_64 and portable x86_64 rows
  reached the 32-minute timeout.
- `instructions` took 12m56s. The completed timing rows took 2m19s
  (`no-ifma`), 2m43s (`no-avx512`), 4m17s (aarch64 `no-sha3`), 4m24s
  (`no-aes`), 4m35s (`no-avx`), 6m08s (`no-ssse3`), 9m12s (`no-adx`), 9m45s
  (aarch64 portable), 12m36s (aarch64 native), and 28m46s (generic portable).
  Native x86_64 and portable x86_64 each ran for 32m18s and did not upload
  timing artifacts.

The `bench-*` artifacts from both runs were downloaded and compared with
`admin/bench-report gate .tmp/bench-second --previous .tmp/bench-first`.
The command exited 1 because the timeout rows left many comparisons without a
baseline. It reported 28 repeated unresolved rows over 1.1x and zero confirmed
Rind slowdowns. This is evidence from a concurrent pair, not a passing weekly
gate.

Every self-hosted row used `sh/export-dev-shell.sh bench-native`. The self-hosted
logs contained no `apt-get`, `rustup` installation, or `cargo install` step. The
hosted `instructions` job installed Nix separately, as expected. Artifact CPU
and runner records were consistent across both dispatches.

| target | runner group and CPU | observed rows |
| --- | --- | --- |
| x86_64 | `public-async`, `Intel(R) Xeon(R) 6973P-C` | all completed x86_64 artifacts |
| aarch64 | `public-async-arm64`, `Neoverse-V3` | all three aarch64 artifacts |

The aarch64 model is `Neoverse-V3`, which the repository documents as the
Microsoft Cobalt 200 host. The requested Cobalt 200 verification therefore
matches the observed runner. The checked-in
`benchmarks/gaps.toml`, `benchmarks/data/tiers.json`, and `docs/benchmarks.md`
were left unchanged. These incomplete, cross-commit dispatches do not support
opening or closing a tier entry, and the existing AMD key-wrap entry remains
recorded.

Queue-build runs overlapped both dispatches. The measured workflow and build-job
latencies were:

| dispatch window | queue run | total workflow | x86 `public` build | arm `public-linux-arm64` build |
| --- | --- | ---: | ---: | ---: |
| first | [52937513591](https://github.com/kixel-ai/rind/actions/runs/52937513591) | 60m16s | 3m22s | 16s |
| first | [52946107917](https://github.com/kixel-ai/rind/actions/runs/52946107917) | 7m46s | 1m29s | 28s |
| first | [52948658382](https://github.com/kixel-ai/rind/actions/runs/52948658382) | 5m05s | 1m37s | 9s |
| first | [52950363562](https://github.com/kixel-ai/rind/actions/runs/52950363562) | 3m43s | 1m24s | 10s |
| second | [52958727137](https://github.com/kixel-ai/rind/actions/runs/52958727137) | 3m06s | 3m04s | 28s |
| second | [52959275144](https://github.com/kixel-ai/rind/actions/runs/52959275144) | 2m28s | 2m26s | 25s |

Orchestrator: keep this PR draft and leave the first post-#3063 scheduled
comparison in `## Waiting`. It is an external scheduled event, and the
dispatch pair must not be presented as a substitute for that scheduled gate.

## Waiting

- GitHub Actions: no post-merge scheduled `bench.yml` run exists yet after [PR #3063](https://github.com/kixel-ai/rind/pull/3063). The Dec 27 weekly workflow's `bench` job was skipped, and the latest completed scheduled benchmark predates the merge. On the first non-skipped post-merge run, download its `bench-*` artifacts, run the scheduled gate, and verify the paired comparison and any tier entries.

## Related

- [Second public-async rollout](https://github.com/kixel-ai/rind/blob/6b95129a824d40625fd767356ea3741b01730260/TESTING.md#second-public-async-rollout) - results for the other Nix-backed x86_64 workflows
