# [S] Delete frozen ?² second-source badge scaffolding and Rattle fragment matches

## Goal

Delete the unused `?²` second-source badge scaffolding, Rattle-fragment matching code, generated ledger page, and policy prose so verification tooling stays small and all effort goes straight toward grounding instructions on audited ISAs for real `✓` marks:

- Remove `SecondSource`, `SECOND_SOURCES`, and their checks from `admin/lean_foundations.py`, `admin/ledger`, and `admin/ledger-test`.
- Delete `proofs/Rind/X86_64/Rattle.lean`, the `rattle` path in `admin/import-proof-quotes` / `admin/proof-quotes` / `admin/sources.toml`, and `Rattle`'s row in `docs/audit/overview.md` (`admin/audit fix`).
- Remove the `### ?²: a second source` section from `CONTRIBUTING.md` and `/rigor/second-sources` links/routes from `proofs/README.md`, `proofs/docs/vg.md`, and `site/` (with `site/scripts/check.ts` and `admin/ledger check` passing cleanly).

Non-goals: weakening `✓` vs. `?` foundation rules, dropping `AeneasVerif/kraken` or `ArmPilot`/Sail grounding quests, or ruling out future evaluation of Rattle as a verified compiler backend (`VISION.md`).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` vision/agents audit, superseding the 2026-12-27 freeze in [#2998](https://github.com/kixel-ai/rind/pull/2998)): ✅ delete the frozen `?²` second-source badge scaffolding, `CONTRIBUTING.md` prose, and `quest/m4/second-source-badge.md` (rejected: keeping unused `SECOND_SOURCES` scaffolding around indefinitely).

Implementation steps:

1. **Delete Python & Lean second-source scaffolding:**
   - Remove `SecondSource` and `SECOND_SOURCES` from `admin/lean_foundations.py`, `second_source_problems()` and `second_sources_page()` (plus `pages["second-sources.md"]`) from `admin/ledger`, and their unit tests from `admin/ledger-test`.
   - Delete `proofs/Rind/X86_64/Rattle.lean` (and any Lean module list / lakefile / `admin/lean-modules` / `admin/lean-reviewed` references), remove `rattle` from `admin/import-proof-quotes`, `admin/proof-quotes`, `admin/sources.toml`, and `admin/upstream-licenses.toml` if listed, and refresh `docs/audit/overview.md` via `admin/audit fix`.
2. **Delete docs & site route:**
   - Delete `### ?²: a second source` in `CONTRIBUTING.md`, the `/rigor/second-sources` links in `proofs/README.md` and `proofs/docs/vg.md`, and the `second-sources` ledger page/route/tests in `site/` (updating `site/inputs.txt` if needed).
3. **Verify:**
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/ledger-test`, `admin/audit check`, and `just ci` (`site`, `ledger`, `ledger-test`, `audit`, `hygiene`).

## Hosts

- linux - checks Lean module closure and runs `just prove lean --changed` and `just ci`

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - the direct route to `✓` that `?²` was working around
