# [S] Fix live shell, proof-driver, foundation-sources, and CT-harness bugs

## Goal

Fix five verified live tooling and test-harness bugs left on `main` (four from unresolved CodeRabbit threads on `#2635`, `#2630`, `#2686`, `#2809`, plus `#2913`'s `ct-qemu` partial-record crash and `thumbv6m` harness gap), each with a targeted regression test.

Non-goals: rewriting `admin/prove` in Python (owned by [decompose-admin-prove](/quest/m0/proof-ergonomics/decompose-admin-prove.md)) or changing any Lean proof statements or `benchmarks/verified.toml` marks.

## Plan

1. **Fix `sh/memory-cap.sh:23-24,36` (from [#2635](https://github.com/kixel-ai/rind/pull/2635)):**
   - Line 24: check `-r "$root/sys/fs/cgroup$cgroup/$file"` (or skip missing files such as `memory.swap.max`) instead of failing under `set -e` and aborting the calling shell / bypassing `sh/subshell.sh`'s `systemd-run` fallback.
   - Line 23: `return 2` instead of `exit 2` when `numfmt` rejects an invalid limit inside the sourced function.
   - Line 36: check that `frag=$(systemctl --user show -P FragmentPath "$unit")` succeeds and is non-empty before constructing `dropins="${frag}.d"`, preventing creation of relative `./.d/zz-rind.conf`.
   - Extend `sh/test-subshell.sh` to cover missing `memory.swap.max`, invalid limit, and empty `FragmentPath`.
2. **Fix standalone `admin/prove lean RindIsa.Rust` (`admin/prove:3451-3455`, from [#2630](https://github.com/kixel-ai/rind/pull/2630)):**
   - Run `drop_code` before `exit 0` in the `RindIsa.Rust` standalone branch (matching `admin/prove:7444`) so standalone ELF checks verify compiled release drop bodies against their proven certificates rather than exiting early.
3. **Fix `admin/foundation_sources.py:262,388-395,422-427` (from [#2686](https://github.com/kixel-ai/rind/pull/2686)):**
   - Acquire `lake.lock` *before* deleting/recreating `GRAPHS` so concurrent `just foundations` runs cannot race on the shared directory.
   - Fail nonzero (rather than exiting `0` while printing `**No source**`) when a source entry maps to an empty `[]` list.
   - Re-check graph freshness before slicing current source lines at recorded offsets, and order by signature count where intended.
4. **Fix `sh/test_affected.py:180-190` (from [#2809](https://github.com/kixel-ai/rind/pull/2809)):**
   - Assert `.on.schedule` is non-empty in `test_site` so the invariant its comment claims ("the schedule covers the omitted inputs") is actually checked.
5. **Harden `admin/ct-qemu` and wire missing `thumbv6m` CT harnesses (from [#2913](https://github.com/kixel-ai/rind/pull/2913) & [#2733](https://github.com/kixel-ai/rind/pull/2733)):**
   - In `admin/ct-qemu:94,118-127`, handle trailing partial `< RECORD.size` bytes cleanly and surface the child's exit status and stderr instead of raising an unhandled `struct.error`.
   - Add `_Static_assert(sizeof(void *) >= 8, ...)` in `admin/ct-qemu-plugin.c:48` guarding the 56-bit `udata` pack.
   - Wire `#2913`'s unauthenticated failure and piece-wise AEAD harnesses (`ct_qemu_failures`, `ct_qemu_aead_pieces`, and applicable portable key harnesses from `rind/src/test/qemu.rs:205-698`) into `rind-tests/thumbv6m/main.rs:111-141`.
6. **Validation:**
   - Run `sh/test-subshell.sh`, `python3 -m unittest sh/test_affected.py`, `admin/prove-test`, `just ci`, and `ct-qemu` / `thumbv6m` checks on Linux.

## Hosts

- linux - exercises `sh/memory-cap.sh`, `admin/prove`, `admin/ct-qemu`, and `thumbv6m` checks
