# [S] Keep the bench instructions job's metrics.json under Kixel Quest's 1 MiB

## Goal

`.github/workflows/bench.yml`'s `instructions` job passes on a full scheduled run: swole writes a `metrics.json` that Kixel
Quest reads in full, for every row the job counts, and uploads it as `kixel-metrics`.

## Plan

The scheduled run on `main` of 2026-12-13 ([run 49067817658](https://github.com/kixel-ai/rind/actions/runs/49067817658))
counted every row but failed at the end with `swole: metrics.json is 1077128 bytes, over the 1048576 Kixel Quest reads`
(swole's `crates/cargo-swole/src/metrics.rs` `LIMIT`, `1 << 20`). The file is already compact JSON. Each of about 1,850
benchmarks carries its instruction count plus the heap and recorded series swole adds, about 580 bytes a row, so the
file grows with every new row. A full local run at swole `efa189299e` with Graviola's non-threaded rustls rows counted
([kixel-ai/rind#1936](https://github.com/kixel-ai/rind/pull/1936)) wrote 1091862 bytes, over by the same margin. Dropping
those 23 rows again would not bring it under.

## Waiting

- Maintainer: how should the `instructions` job fit Kixel Quest's 1 MiB `metrics.json` read?
  - Split the job (Recommended) - run `swole sim` as a matrix over halves of the bench targets, each uploading its own `metrics.json` under 1 MiB, if Kixel Quest merges several `kixel-metrics` artifacts from one run
  - Raise the read limit in Kixel Quest and swole together - one file, no workflow change, but a cross-repo change in both
  - Count fewer series - have swole's `sim --out` write only instruction counts, which loses the heap and recorded series Kixel Quest tracks today

## Related

- [rind's scheduled CI on main passes on every run](/quest/m0/nightly-green/README.md) - the epic this red suite belongs to
