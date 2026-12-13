# [S] Stop the merge queue's mbx builds starting from a cold target

## Goal

On the `public` slots, x86_64 `Build` jobs that compile the whole dependency graph (500+ `Compiling` lines) fall from about a third of builds to the exceptions a dependency or toolchain change causes, so builds write about 1 GB, not 3-6 GB ([measured on kixel-ai/rind#1746](https://github.com/kixel-ai/rind/pull/1746#issuecomment-7648731928)).

## Plan

Of 30 builds of 60 s or more after #1746, 9 recompiled everything and 6 of those wrote 3-6 GB; the rest wrote about 1 GB. Something drops the slot's managed target between jobs.

What the job logs settle (59 `Queue build / Build` jobs on `azure-ci-kixel-ai-public-1`, renamed `azure-x64-kixel-ai-public-1` on 2026-12-13 around 04:00 UTC, from 2026-12-12 22:13 to 2026-12-13 21:34; [kixel-ai/rind#1889](https://github.com/kixel-ai/rind/pull/1889)):

- The version stamp is not it: every job set up mbx 2.0.1, so `queue-build.yml`'s `mbx clean --under "$RUNNER_WORKSPACE"` never ran in that window.
- `Compiling` lines do not measure a cold target, since Cargo prints one for an mbx object-cache hit too. Each task's closing `mbx[cache]: object cache: H hits, M misses` line does. A warm `rs` task misses about 63 (rind's own crates); [job 150847518625](https://github.com/kixel-ai/rind/actions/runs/49041122819/job/150847518625) printed 537 `Compiling` lines but 791 hits and 64 misses, a dropped target that the local object cache refilled.
- Four `rs` tasks missed nearly everything, with no hits from the local store either: 150836633447 (1 hit, 667 misses), 150866998320 (0, 855), 151120217560 (0, 841) and 151217101295 (123 remote hits, 737 misses). 151120217560 was the slot's first `rs` task after six hours with no rind job (09:32 to 15:17 UTC), so the local object store lost those entries while the slot sat idle, not only the target. 151217101295 ran #1939, which bumped `flake.lock`; the other quest bump in the window (#1870, job 150860578473) hit 631 and missed 37, so a lock bump alone does not explain it.
- Each job ends in dotfiles' `ci-cache-gc.sh`, and mbx's job-boundary collection reports removing 90-130 GiB logical of targets "whose checkouts left" on most jobs. These, the 8 GiB pool the public slots share with other repositories, and a guest restart while idle remain the candidates.

Compare the slot's `target.root` (`<home>/mbx-targets/targets/v1/`), its object store, and `mbx stats` at the end of one job and the start of the next after an idle gap, with root where the guest is not visible from the host's shell (it is not on fedora or desktop's), and read `ci-cache-gc.sh`'s log for that window. Fix the cause where it lives, in `kixel-ai/dotfiles` if it is slot configuration. Re-measure with `admin/queue-writes.py` and each task's object-cache misses.

## Waiting

- Maintainer (PC): on the public slot's host, as root, record the guest's mbx `target.root`, object store size and `mbx stats` after one `Queue build / Build` job and before the next once the slot has idled an hour, plus `ci-cache-gc.sh`'s output between them, and post them on this quest's PR; an agent without slot access cannot see either

## Related

- [Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml](/quest/m1/queue-mbx-remote-cache.md) - remote hits cut compile time but not the target's rewrite
