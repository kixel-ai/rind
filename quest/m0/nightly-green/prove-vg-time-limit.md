# [M] Fit x86_64 VG cosimulation into the prove job

## Goal

The x86_64 `vg` row of `prove.yml` completes on main and on a hosted branch dispatch. Preserve the byte, relocation and binding checks, the random and directed cases, and the CPU and Intel SDE comparisons. Leave the passing AArch64 row alone.

## Plan

Decided 2026-12-14 (afk, `/quest-afk`): track the timeout separately from [vendoring VG proofs](https://github.com/kixel-ai/rind/pull/1994). The [December 12 nightly](https://github.com/kixel-ai/rind/actions/runs/48956025748/job/150574105846) took 17 minutes before [directed cases](https://github.com/kixel-ai/rind/pull/1868) landed. The [December 13](https://github.com/kixel-ai/rind/actions/runs/49081026302/job/150975847616) and [December 14](https://github.com/kixel-ai/rind/actions/runs/49234489183/job/151465972331) nightlies and [the branch dispatch](https://github.com/kixel-ai/rind/actions/runs/49264829325/job/151567812701) hit the 90-minute limit. On December 14 both runs passed the byte checks after about 12 minutes and finished only one of 17 cosimulation batches. It sent 1,792,812 cases to SDE and 659,456 to the CPU, with zero disagreements.

- Measure generation and CPU and SDE execution separately using the same seed and instruction groups. Check the cost of moving the directed images through the pipes in `admin/prove`'s `vg_part`.
- Reduce the dominant cost and size the x86_64 job from the measured runtime. Keep every case and compare the executed and skipped counts with the same seed before and after. Check that a deliberate mismatch still fails.
- Dispatch `prove.yml` with `jobs=vg` (its matrix has no row filter) and record x86_64 completion time, peak memory and case counts. Check the next scheduled run on main too.

## Related

- [Self-hosted canary](/quest/m0/nightly-green/public-async-canary.md) - moves the main-branch row and keeps hosted branch dispatches
