# [S] Verify Quest ingests every row of the full benchmark run

## Goal

`.github/workflows/bench.yml`'s `instructions` job passes on a full scheduled run: swole writes a `metrics.json` that Kixel
Quest reads in full, for every row the job counts, and uploads it as `kixel-metrics`.

## Plan

The [December 13 run on main](https://github.com/kixel-ai/rind/actions/runs/49067817658)
counted every row, but Swole rejected the 1,077,128-byte result at its old 1 MiB limit.
The full local run on Swole `efa189299e` in [#1936](https://github.com/kixel-ai/rind/pull/1936)
counted 1,866 rows, including 23 non-threaded Graviola rustls rows. The result was
1,091,862 bytes. Swole exited 1 without writing `metrics.json`.

[Swole #394](https://github.com/kixel-ai/swole/pull/394) raised its limit to 8 MiB.
With Swole `f71ab4f569`, the [cutover](/quest/m5/swole-sim-cutover.md) produced a
1,120,364-byte file locally. [Quest's reader](https://github.com/kixel-ai/quest/blob/171e7cc149a68f086e4b0986830ef347cd0435e7/packages/core/src/core/ci-reports.ts#L76)
accepted all 13,405 metrics for the 1,915 selected rows.

## Waiting

- GitHub Actions: After the cutover lands, check the next full scheduled run on upstream
  `main`. Compare the rows in the uploaded `kixel-metrics` artifact with the full
  non-threaded selection and confirm Quest ingested every row. The narrowed
  `rustls sha2` run on the PR branch cannot verify the full artifact size.

## Related

- [rind's scheduled CI on main passes on every run](/quest/m4/nightly-green/README.md) - the epic this red suite belongs to
