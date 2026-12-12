# [S] Move sh/select.sh's end-to-end selections into sh/test-dispatch.sh

## Goal

`sh/select.sh`'s end-to-end selections (`SELECTIONS` and `selection_errors`, which check what crates a private ML-KEM edit and a `rind/src/lib.rs` edit select) move into `sh/test-dispatch.sh`, next to the selector's other self-tests. Today they live in `admin/test-scope`, which `scope` runs as part of `check` and `rs` runs as `selections`.

## Plan

- Settled in the Plan of derive-adapter-families ([kixel-ai/rind#1798](https://github.com/kixel-ai/rind/pull/1798)). That quest derived each crate's families and left this move for when `test-dispatch` can run with `cargo` and `jq`.
- `sh/select.sh` reads the real workspace's `cargo metadata` and runs `python3 admin/test-scope adapters`. `sh/test-dispatch.sh` runs in a scratch fixture where `cargo` and `jq` are stubbed as failing tools. So run the selections from the checkout before it enters the fixture, and add `cargo`, `jq` and `python3` to the `shell` task's `tools`.

## Waiting

- Maintainer: Still move the selections, or drop this quest? They already run on every change that can break them: `scope` runs them on an edit to `sh/select.sh` or `admin/test-scope*`, and `rs` runs them (`admin/test-scope selections`) on an edit to any crate, whose derived families can change what they select. So the move would only relocate a check that already runs. It would also give the `shell` task three new tool dependencies and add a step to `sh/test-dispatch.sh` before it enters its fixture.
  - Drop this quest (Recommended) - the selections already run on every change that can break them
  - Move them as planned - keeps all the selector's tests in one script, at the cost above

## Related

- [Delete the adapter skip no run applies](/quest/m0/dev-speed/drop-adapter-skip.md) - would delete the selections instead
