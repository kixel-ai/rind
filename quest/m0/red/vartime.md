# [S] Make the release-gating suite vartime pass on main

## Goal

The release-gating `quest.toml` test `vartime` (`sh/subshell.sh ct-vartime -- admin/ct-vartime`) passes again in `main`'s scheduled runs, resolving all 12 unlisted `thumbv6m-none-eabi+kernels` branches tracked in [kixel-ai/rind#3070](https://github.com/kixel-ai/rind/issues/3070). Fix its cause and delete this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `vartime`

Failed scheduled runs:

- [nightly run 52152563494 attempt 1](https://github.com/kixel-ai/rind/actions/runs/52152563494) at `c73583c0da740e52154aeffa49781285a69d7fe6`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/52152563494/job/161266842779)

Root cause (12 unlisted `thumbv6m-none-eabi+kernels` branches reproduced on `main` at `d9af17b6cc11` in `#3070`):

1. `rind::low::generic::limb32::mont::bignum_mul`: branches on `r1, r3, 55 loaded`, while `admin/ct-vartime.toml:166` lists `r1, r3, [sp, #4]`. Caused by `#3011` (`045cde35e`, `rind/src/low/generic/mont.rs:167-177`). `bignum_mul` handles secret operands via `rind/src/mid/rsa_priv/exponents.rs:382` and `rind/src/low/posint.rs:518`.
2. `rind::low::generic::limb32::mont::bignum_montifier`: branches on `r1, r3, 4 loaded`, while `admin/ct-vartime.toml:238` lists `r1, r3, 6 loaded`. Also shifted by `#3011` (`045cde35e`, `rind/src/low/generic/mont.rs:94-128`).
3. `ZeroableBox<kem::DecapsulationKey<_>>` and `ZeroableBox<kem::EncapsulationKey<_>>` (10 findings: `free` branches on 3 to 6 loaded values and `get` on 1, none listed). Caused by `#3012` (`68618d2fb`), which split `rind/src/low/generic/zeroable_box.rs:1-54` out of `zeroise.rs`, moving it out from under `NOT_KERNELS` (`admin/ct-vartime:440-452`, which currently excludes `generic::(blockwise|zeroise)`).

Mandatory security gate (`admin/ct-vartime:105-107`): **never** blindly update `admin/ct-vartime.toml` allowlist counts. `[[branches]]` names arguments but only counts branches on loaded values, so a branch on a secret that replaced a public one would pass unchecked.

Implementation steps:

1. Reproduce with `sh/subshell.sh ct-vartime -- admin/ct-vartime`.
2. Audit the `thumbv6m` disassembly of `bignum_mul` first (55 loaded-value branches on a secret-handling routine) and `bignum_montifier` (`llvm-objdump`). Eliminate avoidable bounds-check or stack-spill branches in `rind/src/low/generic/mont.rs` where practical; only update `admin/ct-vartime.toml` for branches verified from disassembly to depend solely on public lengths, indices, or widths, documenting why.
3. Inspect `rind/src/low/generic/zeroable_box.rs:1-54` and its `thumbv6m` disassembly to confirm `ZeroableBox::{get,free}` only branch on public `Option` tag / allocator state (never secret key bytes), then exclude `zeroable_box` in `NOT_KERNELS` (`admin/ct-vartime:450`) alongside `zeroise`.
4. Verify `sh/subshell.sh ct-vartime -- admin/ct-vartime` passes cleanly (including planted-branch checks) and delete this quest.

## Hosts

- linux - `sh/subshell.sh ct-vartime -- admin/ct-vartime` runs in the Linux `ct-vartime` shell

## Closes

- [#3070](https://github.com/kixel-ai/rind/issues/3070)
