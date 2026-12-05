# Load experiment

The Zen 4 pilot timed four operations on a Ryzen 7 255 desktop running Linux with the performance governor. Each cell summarizes five paired rounds at revision `d3e9615a0d8e3822f56b7fbe61970b0fc6df1689`, alternating the order of load levels between rounds. Criterion warmed up for one second and measured for three. The benchmark ran on logical CPU 5. Each synthetic worker occupied one logical CPU. CPU 13, the benchmark's SMT sibling, was varied independently of the 14 other logical CPUs. [Reported measurements](https://github.com/steelhead99x/rind/pull/235#issuecomment-7028844246)

In [zen4.csv](zen4.csv), ratios divide rind time by competitor time, so smaller favors rind. The clock is the measured frequency of CPU 5. The source reports medians and observed extrema to three decimal places. It supplies only medians for idle, hence the empty range fields. The experiment had no unprivileged access to the package energy counter.

With only the SMT sibling busy, AES-128-GCM's median moved from 0.908 to 0.860, an absolute difference of 0.048. All five loaded rounds fell between 0.858 and 0.862. A tight spread can therefore coexist with a shift larger than 2%. With every other CPU and the sibling busy, SHA-256's median stayed near idle (0.992 versus 0.994), but individual rounds fell on both sides of 1 (0.957 to 1.005).

Keep shared-load timings diagnostic until a second host class and a real CI or agent workload have been measured against quiet runs. Testing an adaptive acceptance rule also needs the round-level pairs, an independent quiet rerun, and the cost of replaying the same background workload under both strategies. The pilot's extrema cannot establish a bootstrap interval or a false-rejection rate.

## Shared NixOS desktop

On December 2 the collector ran five rounds on CPU 0 of the project's shared Ryzen 9 5900XT desktop. Background work continued under the ordinary scheduler. The one-minute load average at the ends of the triplets ranged from 5.89 to 14.42. Ten of the twenty comparator pairs differed by more than 2%, including all five Argon2id pairs. The table uses the paired-ratio and control definitions below. [Round timings and host readings](nixos-shared.json)

| Operation | Median rind / competitor | Fixed-sample 95% bootstrap interval | Controls over 1.02 |
| --- | ---: | ---: | ---: |
| AES-128-GCM seal, 16 KB | 0.516 | 0.384 to 0.517 | 2/5 |
| Ed25519 verify | 0.670 | 0.655 to 0.675 | 1/5 |
| SHA-256, 16 KB | 0.991 | 0.982 to 1.116 | 2/5 |
| Argon2id, 16 MiB t=1 p=1 | 0.625 | 0.421 to 1.151 | 5/5 |

The quiet rerun stopped at the idle check with 19.4 of 32 CPUs busy, above the existing limit of 3.2. Without a quiet result on this machine, the ten control rejections cannot be classified as false rejections. Both machines measured so far are x86 desktops.

## Collect round-level data

Run the collector from a clean checkout on the selected host. On Linux, pick a logical CPU in the process's allowed set. Use the same CPU, revision and compiler flags for every run. On macOS omit `--cpu`. The example takes five rounds per condition, matching the pilot.

```sh
mkdir -p .tmp
nix develop --command quest gate benchmarks/load/collect sweep --cpu 5 --rounds 5 --out .tmp/sweep.json
nix develop --command quest gate benchmarks/load/collect shared --cpu 5 --rounds 5 --out .tmp/shared.json
nix develop --command quest gate benchmarks/load/collect quiet --cpu 5 --rounds 5 --out .tmp/quiet-rerun.json
```

A sweep runs 0%, 25%, 50%, 75% and 100% of the eligible logical CPUs, reversing level order on alternate rounds. Linux pins the benchmark and each worker separately. Where the benchmark has SMT siblings, it repeats the sweep with those siblings busy. macOS schedules workers host-wide. Percentages round to the nearest whole worker, with halves rounded up. Each row records actual placements (a null entry denotes one unpinned worker). For a single synthetic condition, use `stressed --percent 50` and optionally `--sibling-busy` on Linux. Each worker repeatedly hashes a cache-resident 64 KiB buffer. For `shared`, run during the host's ordinary CI or agent work. The collector adds no workers in that mode. Quiet and synthetic conditions require the report's existing host idle check before and after each block.

The pinned swole times the comparator, rind, then the comparator again for each operation. The two comparator timings expose drift across the rind timing. For each triplet, divide rind time by the geometric mean of the comparator times for the paired ratio, and divide the larger comparator time by the smaller for the control spread. All three nanosecond values are retained. The elapsed wall time includes swole launch and Cargo overhead. The output includes the revision, toolchain, host model, load averages, runnable counts, and available thermal and clock readings. Linux counts runnable tasks and macOS counts runnable processes. Linux package energy counters and Pi 5 PMIC snapshots are recorded where readable. Empty energy sources mean there was no supported readable sensor. The readings bracket the triplet and include other host activity. Per-library joules per operation need separate measurement windows and operation counts.

## Compare the runs

Choose the first round at which to evaluate the adaptive rule before collecting data. For example, after five rounds:

```sh
benchmarks/load/summarize .tmp/sweep.json .tmp/quiet-rerun.json --shared .tmp/shared.json --first-look 5 > .tmp/ratios.csv
```

For each operation and condition the table gives the median ratio, its absolute difference from the sweep's quiet median, and a 95% percentile interval from 2,000 bootstrap resamples of whole rounds. It counts control spreads over 1.02. From the chosen first look it tests each prefix for an interval narrower than 2% of its median. At the first such look it records how many controls in the prefix exceeded 1.02 and whether the independent quiet median fell outside the prefix interval. Empty fields mean the width target was never reached. These repeated looks describe the stopping rule on collected data. The nominal 95% coverage applies to a fixed sample size, and a quiet median outside the interval also has sampling uncertainty of its own.
