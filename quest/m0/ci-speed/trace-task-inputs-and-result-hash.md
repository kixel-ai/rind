# [M] Auto-verify quest.toml task inputs and derive admin/prove result_hash lists

## Goal

Add a fast static AST/manifest verifier in `just check` (plus a Linux `strace -e trace=openat` self-test in nightly `check.yml`) that checks every repo file read by Python/shell CI and proof tasks is declared in `quest.toml` `paths`/`inputs` and `admin/lean-modules`, and derive `admin/prove`'s 60+ path `result_hash` list from a single shared source so new helper scripts and workflow edits stop causing silent cache-soundness gaps or review rounds.

Non-goals: modifying `kixel-ai/quest` itself, tracing inside `cargo`/`rustc`/`lake` compilations (which Cargo metadata and Lake track), or adding `strace` as a prerequisite for local macOS/Windows `just check`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ hybrid approach — static Python AST + single-sourced `result_hash` verification in `just check` on all platforms, plus a Linux `strace -e trace=openat` nightly self-test in `check.yml` over the non-Cargo admin/shell tasks (rejected: static AST only without dynamic `openat` tracing).

Evidence: 100+ hand-maintained path declarations currently drift across `quest.toml` (53 `paths`/`inputs` blocks), `admin/lean-modules` (16 regex rules), `admin/prove:7244` (60+ hardcoded `result_hash` paths), `sh/test_affected.py` (17 cross-check tables), and `admin/test-scope.toml` (10 family maps). Missing entries repeatedly surface in review or CI breakages (e.g., [kixel-ai/rind#2783](https://github.com/kixel-ai/rind/pull/2783) missing `.github/workflows/bench.yml` in `[tests.bench-test]`, [kixel-ai/rind#2493](https://github.com/kixel-ai/rind/pull/2493), [kixel-ai/rind#2506](https://github.com/kixel-ai/rind/pull/2506), [kixel-ai/rind#2816](https://github.com/kixel-ai/rind/pull/2816)).

Implementation guidance:
1. **Static AST & import-closure check (`admin/check-task-inputs`, wired into `[tests.shell]` / `just check`)**:
   - Parse `quest.toml` task `paths` + `inputs` + `invalidate_all`.
   - For each Python script invoked by a `quest.toml` task (and `admin/prove`), walk its transitive local Python imports (`ast` + `SourceFileLoader` / `importlib` targets) and static `ROOT / "..."` / `Path("...")` string literals, verifying every referenced tracked file is covered by the invoking task's `paths`/`inputs` (or an explicit allowlist with reason for write-only or optional outputs).
   - Single-source `admin/prove`'s `lean` `result_hash` script/input list from `admin/lean_dependencies.py` + `admin/lean-modules` metadata instead of maintaining a parallel 60-file hardcoded shell list at `admin/prove:7244-7250`.
2. **Nightly dynamic `strace` verification (`[tests.task-inputs-trace]` in `quest.toml`, `tier = "nightly"`, `os = ["linux"]`)**:
   - Add `strace` to the appropriate Nix dev shell (`flake.nix`) if not already present.
   - Trace `openat`/`openat2` (filtering to existing tracked repo files under `$PWD`, ignoring `.git/`, `.tmp/`, `target/`, `.direnv/`) while running the fast non-Cargo admin/shell tasks (`audit`, `bench`, `bench-test`, `compat`, `drops`, `gh`, `ledger`, `ledger-test`, `license`, `prove-test`, `shell`, `versions`).
   - Fail loudly if any tracked repo file opened for reading during a task is not covered by that task's `quest.toml` `paths`/`inputs` or `[repo] invalidate_all`.
3. **Verify**:
   - Add a unit test proving that removing an imported file or opened fixture from a synthetic `quest.toml` entry is rejected by both the static and `strace` checks.
   - Run `just ci` and confirm the nightly `task-inputs-trace` task passes cleanly on Linux with zero false positives.

## Hosts

- linux - runs the `strace -e trace=openat` dynamic file-access self-test

## Related

- [Decompose the 7,437-line admin/prove Bash monolith into modular Python](/quest/m0/proof-ergonomics/decompose-admin-prove.md) - simplifies Python module import tracing across `admin/prove`
