# [XS] Confirm deterministic nightly task cache on main

## Goal
After the deterministic nightly task keys land, confirm Quest task-cache hits across two consecutive scheduled `Check` runs on `main` on the normal `public-async` runner. Keep the network, Git-base, and unlocked tasks uncached.

## Plan
The task-key implementation and local cold, hit, and targeted-input invalidation checks are complete. [Check passed on public-async](https://github.com/kixel-ai/rind/actions/runs/50669026953) after the setup fixes. Confirm cache hits on two consecutive scheduled runs.

## Related
- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - batched scheduled `Check` execution that will reuse cached nightly tasks
