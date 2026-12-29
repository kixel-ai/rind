# [M] Consolidate and shrink the 116k-LOC admin/ verification tooling tree

## Goal

Audit and ruthlessly prune `admin/` (116,150 LOC on 2026-12-29—larger than `rind/src/mid` + `rind/src/high` combined at 81,797 LOC) after `armv7` and VG pruning settle which backends remain: delete dead scripts, importers, and fixtures, collapse duplicated manifest/ELF/Lean/subprocess helpers across `admin/`, and trim self-test bloat while keeping every verification invariant and negative test intact (`AGENTS.md`).

Non-goals: loosening any verification check, deleting negative tests, duplicating `admin/hol-axioms-armv7` removal in [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md), duplicating `admin/lake-cache-sync` retirement in [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md), or duplicating fixture isolation in [right-size-pr-tasks-and-test-scope](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit): ✅ plan an `admin/` consolidation and LOC-diet quest after `armv7` and VG pruning settle (rejected: leaving `admin/` growing past `rind`'s own Rust core).

Baseline measured 2026-12-29 (`116,150` LOC across `admin/`, excluding `.json`/`.svg`/`.png`):
- `admin/sail/Armv9.lean.txt` (10,175), `admin/bench-report` (5,198) + `admin/bench-report-test` (2,850), `admin/hol-axioms` (4,162) + `admin/hol-axioms-armv7` (2,166, deleted by `#3126`), `admin/spec-tests/src/cases.rs` (3,501), `admin/vg-bridges` (2,457), `admin/ct-vartime` (2,401), `admin/lean_foundations.py` (2,304), `admin/lean_dependencies.py` (2,229), `admin/import-sail` (1,616), `admin/parse-asm/driver.py` (1,583), `admin/lake-cache-sync` + test (2,974), `admin/prove-bytes-test` (1,437), `admin/ledger` + test (2,547).

Implementation steps:

1. **Re-inventory after `armv7`/VG cuts land:**
   - Measure per-file LOC across `admin/` after [drop-armv7-asm-and-proofs](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md), [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs/README.md), and [delete-second-source-badge](/quest/m0/scope-diet/delete-second-source-badge.md) land; identify every script, generator, or fixture no longer referenced by `quest.toml`, `justfile`, `.github/workflows/`, or `admin/prove`.
2. **Delete dead tooling and collapse shared helpers:**
   - Delete orphaned scripts, unused importers/generators, and dead code paths (e.g., retired `armv7`/VG/dispatch branches left behind in `admin/bench-report`, `admin/ledger`, `admin/vg-bridges`, `admin/lean_dependencies.py`, and `admin/prove_lib/`).
   - Extract genuinely shared Python helpers (ELF/Mach-O symbol reading, Lean module/replay manifest loading, git/subprocess runners) so `bench-report`, `ledger`, `audit`, and `prove_lib` stop duplicating parsers—deleting redundant copies rather than adding a new abstraction layer.
   - Tighten duplicated boilerplate in `admin/*-test` suites without weakening a single negative test or security assertion.
3. **Validate and report:**
   - Record before/after `admin/` file count and LOC in the PR body.
   - Run every affected `admin/` self-test suite, `admin/ledger check`, `admin/audit check`, `admin/bench-report check`, and `just ci`.

## Related

- [Drop armv7 assembly, AArch32 HOL Light proofs, and 32-bit ARM runtime CI](/quest/m0/scope-diet/drop-armv7-asm-and-proofs.md) - deletes `admin/hol-axioms-armv7*` and armv7 importer branches first
- [Delete frozen ?² second-source badge scaffolding and Rattle fragment matches](/quest/m0/scope-diet/delete-second-source-badge.md) - deletes `SECOND_SOURCES` and Rattle-quote code first
- [Spike proving a kept VG kernel directly on ArmPilot without VerifiedGarbage/](/quest/m0/proof-speed/direct-armpilot-vg-pilot.md) - if successful, enables retiring `admin/vg-bridges` and `admin/import-vg*`
- [Run the ledger and bench self-tests on fixtures alone](/quest/m0/ci-speed/right-size-pr-tasks-and-test-scope.md) - sibling `admin/*-test` cleanup
