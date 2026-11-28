# [M] Shorten the warm Rust edit-to-test loop

## Goal

Reduce the time from editing a rind primitive to seeing its affected test result on a developer host.

## Plan

Start with the scoped `just check` and shared mbx cache. Repeat a representative edit after the first has primed incremental state. Record the edit, host, cache state, selected targets, compile/link time, test time and wall time. Fix cache misses with their existing owner.

If unrelated targets or dependencies dominate, narrow what Cargo builds. For example, separate differential-test dependencies if they delay a primitive's own tests, or move bench and fuzz target compilation to the jobs that exercise them. Keep each affected target covered and demonstrate the before and after on the same edit. A crate split has to save enough time to justify maintaining it.

## Related

- [Shared build cache in the dev shell](/quest/m2/mbx-dev-shell.md) - owns cache activation
- [CI speed](/quest/m0/ci-speed/README.md) - owns check selection and the merge gate
