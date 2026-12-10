# [XS] Measure the merge queue's writes once it builds through mbx

## Goal

A day of rind's merge queue building through mbx shows how far its x86_64 `Build` job's disk writes per job fell, recorded on [kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746), the PR that switched it.

## Plan

- The 2026-11-13 baselines came from nixos's retired `container@rind-ci` (about 5.7 GB a job, then about 3.3 GB with `CARGO_INCREMENTAL=0`, from dotfiles#135). rind's queue now runs on the `public` runner slots (dotfiles' `ci-slot/`), which other repositories share, so take a fresh before window on them too: rind's queue jobs before #1746 landed, from the same source as the after window.
- Attribute writes to rind's jobs, not the slot's other work: for example the slot guest's IO accounting over each rind `Build` job's start and end times (`gh api -X GET repos/kixel-ai/rind/actions/workflows/queue.yml/runs -f event=merge_group -f created=...`), or the managed target's and store's growth across jobs.
- `queue-build.yml` runs main's copy, so the first group after #1746 lands is the first to build through mbx. Its first job also drops the runner's managed targets once (the version stamp) and fills the store, so start the window after it.
- Before review, #1746 measured a second build from a fresh checkout at 377 MB written for a 2.36 GB target, against a cold build's full target and store. Note the runners' result on #1746. If writes did not fall well below the before window, find which builds still write (for example `biotop` or the managed targets' growth) and fix them here.

## Scheduled

- 2026-12-12 - a full day after the switch can land
