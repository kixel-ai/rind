# [S] The README reports unconditional composite proofs on every CPU

## Goal

The generated README lists portable X-Wing without “some CPUs” while keeping
that qualifier for composites whose components require particular CPUs.
[The portable X-Wing proof](https://github.com/kixel-ai/rind/pull/2000)
exposed this when every component earned an unconditional ✓.

## Plan

- In `admin/bench-report`, resolve `needs` for the architecture when summarizing
  universal coverage. The current test treats any dependency as a restriction.
- Exercise unconditional and CPU-restricted components in `admin/bench-report-test`
  and render the report.
