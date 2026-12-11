# [S] Move sh/select.sh's end-to-end selections into sh/test-dispatch.sh

## Goal

`sh/select.sh`'s end-to-end selections (`SELECTIONS` and `selection_errors`, which check what crates a private ML-KEM edit and a `rind/src/lib.rs` edit select) move into `sh/test-dispatch.sh`, next to the selector's other self-tests. Today they live in `admin/test-scope check`, whose own job is checking the map against rind's tests.

## Plan

- Settled in the Plan of derive-adapter-families (https://github.com/kixel-ai/rind/pull/1798). That quest derived each crate's families and left this move for when `test-dispatch` can run with `cargo` and `jq`.
- `sh/select.sh` reads the real workspace's `cargo metadata` and runs `python3 admin/test-scope adapters`. `sh/test-dispatch.sh` runs in a scratch fixture where `cargo` and `jq` are stubbed as failing tools. So run the selections from the checkout before it enters the fixture, only when the diff changes `sh/select.sh` or `admin/test-scope*`, and add `cargo`, `jq` and `python3` to the `shell` module's `tools`.

## Waiting

- Maintainer: Still move the selections, or drop this quest? A `sh/select.sh` edit already runs them today: `sh/dispatch.sh`'s root-orchestration rule selects every module for it, `scope` included, as the `just check` run of https://github.com/kixel-ai/rind/pull/1798 showed. So the move would only relocate a check that already passes. It would also give the `shell` lint three new tool dependencies and add a step to `sh/test-dispatch.sh` before it enters its fixture.
  - Drop this quest (Recommended) - the selections already run on every change that can break them
  - Move them as planned - keeps all the selector's tests in one script, at the cost above
