# [XS] Confirm deterministic nightly task cache on main

## Goal
After the deterministic nightly task keys land, confirm Quest task-cache hits across two consecutive scheduled `Check` runs on `main` on the normal `public-async` runner. Keep the network, Git-base, and unlocked tasks uncached.

## Plan
The task-key implementation and local cold, hit, and targeted-input invalidation checks are complete. Run the live confirmation after [Verify Check and x86-cpu on public-async after the setup fixes](/quest/m0/nightly-green/public-async-remaining.md) confirms `check.yml` is green on `public-async`.

## Related
- [Verify Check and x86-cpu on public-async after the setup fixes](/quest/m0/nightly-green/public-async-remaining.md) - prerequisite for the scheduled confirmation
- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - batched scheduled `Check` execution that will reuse cached nightly tasks
