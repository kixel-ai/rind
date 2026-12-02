# [XS] Run just ci's Rust checks on the admin workspace crates a branch changes

## Goal

A branch that changes `admin/spec-tests` or `admin/wasm-fixture`, both members of the root workspace, gets `just ci`'s Rust formatting, lint, and test checks on that crate before the merge queue, as a change under `rind*/` does.

## Plan

`sh/dispatch.sh`'s `rs` module matches `^(rind[^/]*/|fuzz/|thirdparty/|...)`, so `just ci-select` answers `rust=false` for a branch that edits only `admin/spec-tests/src/`. [The spec-twins PR](https://github.com/kixel-ai/rind/pull/1235) found this when `cargo fmt --check` failed on a line `just ci` had passed. Only the nightly `just gate` (`ci --all`) checks these crates today.

- Add `admin/[^/]+/(src/|Cargo\.toml$)` to the pattern. Confirm that `sh/select.sh` narrows to the changed admin crate and doesn't build the whole workspace.
- Confirm the queue's `CHECK_QUEUE` subset covers it.
- The maintainer kept this follow-up on [the twins' PR](https://github.com/kixel-ai/rind/pull/1235#issuecomment-7328075695) (2026-12-01).
