# [S] admin/ct-vartime refuses a jump-table dispatch another branch enters

## Goal

`admin/ct-vartime` fails closed (`cannot follow`) on any jump-table dispatch sequence whose instructions between the table load and indirect jump are targeted by an incoming branch or jump-table entry, upholding `PLATFORMS.md`'s every-path claim.

## Plan

Found by the re-review of [kixel-ai/rind#1096](https://github.com/kixel-ai/rind/pull/1096) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). In `admin/ct-vartime:560-585`, `dispatch(i)` recognizes LLVM's jump-table sequence (`movsxd` -> `add` -> `jmp`) by walking backward linearly in `earlier()`, stopping only at outgoing control-flow instructions. It never checks whether any instruction between the load and the indirect jump is an incoming branch target (or label / jump-table target), so a branch landing mid-sequence with an offset computed elsewhere would still be treated as bounded by the table.

- Collect every instruction address/index targeted by a direct branch, jump-table entry, or label in the function (preferring a single-entry invariant over a general dataflow engine).
- Refuse a jump-table dispatch in `dispatch()` / `earlier()` whenever any instruction strictly after the recognized table load through the indirect jump is an incoming target, stopping the scan with `cannot follow`.
- Add unit/fixture tests in `admin/ct-vartime`'s test suite covering both a rejected ambiguous mid-sequence join and a passing single-entry jump-table dispatch control.
- Run `admin/ct-vartime` on every target it checks to confirm no current code trips it, and run `just ci`.

## Closes

- [#1388](https://github.com/kixel-ai/rind/issues/1388)
