# [S] Benchmark rows on desktop show its E-cores beside its P-cores

## Goal

In each benchmark report refresh, a speed gap on `desktop`, the one hybrid Intel host in the report, shows how rind and the fastest library compare on its E-cores as well as its P-cores. A gap that reverses on the E-cores is visible before anyone plans a quest on it.

## Plan

Found by [kixel-ai/rind#1166](https://github.com/kixel-ai/rind/pull/1166) and [kixel-ai/rind#1181](https://github.com/kixel-ai/rind/pull/1181). `collect` times `desktop` on its last two P-cores, as the [epic](/quest/m2/bench/README.md) decided on 2026-11-27, and both Arrow Lake AEAD quests that this produced turned on the E-cores. Under rind's glue, VG's ChaCha20-Poly1305 took 0.86 to 0.91 of aws-lc's time at 16 KB on the P-cores and 1.07 to 1.09 on the E-cores. VG's AES-GCM lost 0 to 6% on the E-cores from 10 KB. Each finding needed a manual run pinned with `taskset` to separate the two.

- Reserve two E-cores beside the two P-cores, reading `/sys/devices/cpu_atom/cpus` as `reserve_candidates` reads `cpu_core` today, and time the same rows on each. `desktop`'s Core Ultra 7 270K Plus has 8 P-cores (CPUs 0 to 7) and 16 E-cores (8 to 23).
- swole picks the PMU with the most allowed CPUs, which on `desktop` is `cpu_atom`, so pin each pass to one core type, as `taskset -c 8-23` did in #1166.
- The gap table names which core type each `desktop` gap is on. `gaps.toml` lets an entry cover one core type or both.

## Waiting

- Maintainer: Should `admin/bench-report collect`, which refreshes the benchmark report, also time `desktop`'s E-cores, reserving two of them beside the two P-cores that the 2026-11-27 decision reserves?
  - Time both core types (Recommended) - both Arrow Lake VG switches turned on E-core results that the report cannot show, and a hybrid CPU's threads run on either kind
  - Keep P-cores only - the run reserves no extra cores, and E-core checks stay manual for each quest
