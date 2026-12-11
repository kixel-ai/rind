# [S] Run sh/select.sh's end-to-end selections on a change to sh/select.sh

## Goal

A change to `sh/select.sh` runs the end-to-end selections `admin/test-scope check` now holds as `SELECTIONS` (which crates a private ML-KEM edit and a `rind/src/lib.rs` edit select), so a broken selector fails before review. Today they run only in the `scope` module, which `sh/dispatch.sh` selects for `admin/test-scope`, its map, and `rind/tests/`, never for `sh/select.sh` itself.

## Plan

- Move `SELECTIONS` and `selection_errors` from `admin/test-scope` into `sh/test-dispatch.sh`, which `check:shell` runs on every change. `sh/select.sh` reads the real workspace's `cargo metadata`, so add `cargo` and `jq` to the `shell` module's `tools` and run these selections from the checkout before `sh/test-dispatch.sh` enters its scratch fixture, where `cargo` and `jq` stay stubbed as failing tools.
- Settled in the Plan of the [derive-adapter-families quest](https://github.com/kixel-ai/rind/pull/1798), which derived each crate's families and left this move for when `test-dispatch` can run with `cargo` and `jq`.
