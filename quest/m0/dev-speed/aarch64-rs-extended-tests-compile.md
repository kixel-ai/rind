# [XS] Compile rind lib tests on aarch64 without default features

## Goal

`just ci` passes on an aarch64-linux host: the `rs-extended` tasks build `rind`'s lib tests under `--no-default-features` there, which now fails with `cannot find module or crate mldsa_rej_uniform_vartime in this scope` at `rind/src/low/tests.rs:258`, failing every `rs-extended:*` task and so the pre-push hook for any change that reruns them (found while running `just ci` for [kixel-ai/rind#1898](https://github.com/kixel-ai/rind/pull/1898), which does not touch that code).

## Plan

- Reproduce with `just ci` on an aarch64-linux host, find which backend gating `tests.rs:258` assumes against `rind/src/low/mod.rs:395-401`, and make the test and its imports use the same gating.
