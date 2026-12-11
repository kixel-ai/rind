# [M] Split bench-report and hol-axioms Python monoliths into packages

## Goal

Decompose the two largest Python monoliths — `tools/bench/bench-report` (3,481 lines) and `tools/prove/hol-axioms` (2,532 lines) — into clean Python packages behind thin CLI entrypoints, preserving byte-identical generated Markdown/SVG/JSON reports and `proofs/Rind/*/Generated/S2nBignum.lean` outputs with all unit and mutation tests passing under `pytest`.

Non-goals: changing benchmark methodology, SVG styling, regression thresholds, or HOL-to-Lean translation semantics.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ split `bench-report` and `hol-axioms` into proper Python packages under `tools/` (rejected: keeping single-file 2.5k–3.5kL scripts).

Implementation guidance:

1. **Split `tools/bench/bench-report` into `tools/bench/report/`:**
   - `collect.py` — host collection, core reservation / macOS `taskpolicy`, swole invocation.
   - `ingest.py` — weekly result import and schema normalization.
   - `render.py` — `docs/benchmarks.md`, `README.md` comparison table, `benchmarks/report.json`, and `overview*.svg` rendering.
   - `gate.py` — regression gating against `benchmarks/gaps.toml` and previous weekly runs.
   - Thin CLI entrypoint `tools/bench/bench-report` delegating to `tools.bench.report.cli`.
2. **Split `tools/prove/hol-axioms` into `tools/prove/hol_axioms/`:**
   - `parse.py` — HOL Light JSON theorem/definition loader and TOML config parsing.
   - `translate.py` — HOL-to-Lean term/type/vocabulary translation.
   - `emit.py` — Lean file emitter (`S2nBignum.lean`) and formatting.
   - `verify.py` — byte/symbol cross-checking against `apple_bytes` / `prove_bytes` helpers in `tools/lib/`.
   - Thin CLI entrypoint `tools/prove/hol-axioms` delegating to `tools.prove.hol_axioms.cli`.
3. **Validation:**
   - Verify byte-identical output from `tools/bench/bench-report render` and `tools/prove/hol-axioms` against committed artifacts (`git diff` empty).
   - Run full `pytest` suite (including all `bench-report` and `hol-axioms` mutation tests) and `just ci`.

## Required

- [Unify sh/ and admin/ into tools/ with shared Python package and full shellcheck](/quest/m2/repo-layout/unify-tools-tree.md) - establishes `tools/lib/` Python package layout and unified `pytest` runner first
