# [S] rind's library tests rebuild incrementally under mbx

## Goal

After an edit to a rind primitive, `just check` through mbx rebuilds rind's library test binary incrementally, so the warm edit-to-test loop no longer waits on a from-scratch compile of it.

## Plan

Measured on 2026-11-29 (Apple M5 Pro, mbx 1.31.0, a body edit to `rind/src/mid/chacha20poly1305.rs`): after [warm-rust-edit](https://github.com/kixel-ai/rind/pull/1209), the warm `just check` takes about 25 s. Rind's lib-test unit is its critical path, at 14-17 s, while the rlib and the nine scoped integration tests finish within 8 s.

mbx forces `CARGO_INCREMENTAL=0` and gives an edited workspace crate private incremental state instead ("learned incremental"), but not this unit, for two reasons:

- It skips any compile above opt-level 0, since rustc's local ThinLTO rewrites the previous session in place (mbx's `docs/incremental.md`). `test-fast` is opt-level 1. `lto = "off"` in `[profile.test-fast]` lifts that: rind's rlib then compiles incrementally (4 s to 2-3 s).
- It does not cover a linked test binary, which it bypasses as `unportable-native-link`, even with `lto = "off"` or `MBX_INCREMENTAL=1`.

The same unit built incrementally by plain Cargo, outside mbx, rebuilds in 3 s instead of 14 s. But plain Cargo's whole warm `just check` took 36-46 s, slower than mbx's 25 s, so measure the whole loop before and after, not the unit alone, and check what `lto = "off"` costs rind's test run times.

Once mbx covers the unit, add `lto = "off"` to `[profile.test-fast]` if it is still needed, and measure again.

## Waiting

- Maintainer: mbx is jdx/mr-boxington, outside the orgs agents may post in. May an agent file a feature request there to extend learned incremental to a workspace crate's linked test binaries, with the measurements above?
  - File it (Recommended) - it removes the largest remaining cost of the warm loop, and only mbx can fix it
  - Don't file it - the loop stays about 25 s, and this quest is deleted

## Related

- [Shared build cache in the dev shell](/quest/m2/mbx-dev-shell.md) - puts mbx in the dev shell, where this loop then runs
