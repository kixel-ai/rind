# [S] Split sh/dispatch.sh into per-task scripts and modularize rind/src/low/mod.rs

## Goal

Eliminate the remaining two non-proof central code conflict magnets:
1. Decompose `sh/dispatch.sh` (177 commits in 90 days, 65 in 14 days) into a thin dispatcher invoking focused per-task scripts under `sh/tasks/<task>.sh`, updating `quest.toml` task `inputs` so editing one task script invalidates only that task's cache instead of every task reading `sh/dispatch.sh`.
2. Split `rind/src/low/mod.rs` (141 commits in 90 days, currently bypassing `sh/select.sh --no-dependents-on-low` and `admin/test-scope` family narrowing whenever any backend adds or rewires a kernel) into per-family internal submodules (`rind/src/low/aes.rs`, `low/curves.rs`, `low/hash.rs`, `low/pq.rs`, `low/rsa.rs`, etc.) so backend wiring changes stay isolated by primitive family and preserve `admin/test-scope` narrowing.

Non-goals: changing any `sh/dispatch.sh task <name>` CLI behavior, altering `rind`'s public Rust API, or extracting a separate `rind-low` crate ([extract-rind-low](/quest/m4/extract-rind-low.md)).

## Plan

Evidence (reproducible from `git log --since='90 days ago' --first-parent`): `sh/dispatch.sh` (177 commits in 90 days, 65 in 14 days) mixes unrelated task runners (`rs`, `abi-check`, `drops`, `drop-listings`, `bench`, `ledger`, `license`, `cross`, `wasm`, `msrv`, `vartime`, etc.) in one shell script, causing frequent merge collisions and broad cache invalidation whenever any single task changes. `rind/src/low/mod.rs` (141 commits in 90 days) sits on the unscoped root-file fallback path of both `sh/select.sh` and `admin/test-scope`, forcing full dependent crate rebuilds on private backend wiring edits.

Implementation guidance:
1. **Decompose `sh/dispatch.sh` -> `sh/tasks/<task>.sh`**:
   - Keep `sh/dispatch.sh` as a minimal entrypoint (shared helper library `sh/tasks/lib.sh` + dispatch to `sh/tasks/<task>.sh`, preserving exact CLI flags, `CHECK_*` env vars, and exit codes).
   - Move each task's implementation into `sh/tasks/<task>.sh` (grouping tightly coupled pairs such as `rs` + `rs-extended` only where they share execution helpers) and narrow each `[tests.<task>]` entry in `quest.toml` to depend on `sh/dispatch.sh`, `sh/tasks/lib.sh`, and its own `sh/tasks/<task>.sh`.
   - Update `sh/test-dispatch.sh` and `sh/test_affected.py` to cover the split layout and assert that editing `sh/tasks/bench.sh` does not invalidate `rs` or `abi-check`.
2. **Modularize `rind/src/low/mod.rs` by primitive family**:
   - Extract family-specific `#[cfg(target_arch = "...")]` re-export blocks and glue helpers from `rind/src/low/mod.rs` into per-family internal submodules (`rind/src/low/aes.rs`, `low/curves.rs`, `low/hash.rs`, `low/pq.rs`, `low/rsa.rs`, etc.) while keeping `low::*` crate-internal paths identical so callers and Aeneas `--start-from` paths stay unchanged (or cleanly updated in lockstep).
   - Map each new per-family module in `admin/test-scope.toml` so private backend wiring edits narrow to that family in `admin/test-scope` and respect `sh/select.sh --no-dependents-on-low`.
3. **Verify**:
   - Run `sh/test-dispatch.sh`, `sh/test_affected.py`, `admin/test-scope --check`, `just check`, and `just ci` (including cross-compilation checks on `aarch64`, `armv7`, and `portable` targets via `just ci --all` or `CHECK_MODULES=cross just ci`).

## Related

- [Right-size PR task triggers and close all unmapped admin/test-scope files](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - maps the newly split `low/` modules cleanly in `admin/test-scope.toml`
- [Auto-verify quest.toml task inputs and derive admin/prove result_hash lists](/quest/m0/ci-speed/trace-task-inputs-and-result-hash.md) - verifies each per-task script's `quest.toml` inputs stay complete
- [Extract rind-low crate to speed up mid/high Rust edits](/quest/m4/extract-rind-low.md) - cleaner crate boundary once `low/mod.rs` is modularized
