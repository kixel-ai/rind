# [M] Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown

## Goal

Shard `benchmarks/lean-proofs.json` into per-target/per-family files under `benchmarks/lean-proofs/` (removing the single-file line-2 global `"checksum"` conflict magnet while keeping `@kixelated` CODEOWNERS protection), un-commit generated `proofs/ledger/*.md` (rendering the TCB & Axiom Ledger directly on the website), and stop requiring ordinary proof PRs to regenerate `docs/benchmarks.md`, so disjoint proof PRs stop colliding in the merge queue.

Non-goals: weakening offline verdict/mark validation in `just ci` or `admin/bench-report`, removing public rigor/ledger/benchmark documentation from the website, or re-introducing a commit bot for `lean-proofs.json` (dropped in `5447f4ccb`).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit; reconciled across waves): ✅ shard `benchmarks/lean-proofs/` by target/family, un-commit generated `proofs/ledger/*.md` (render on the website and update `site/src/lib/rigor.ts` + `docs/audit/overview.md`), and decouple `docs/benchmarks.md` from ordinary proof/verdict PRs while keeping `docs/benchmarks.md` committed and refreshed on benchmark, build-cost, and release refreshes (moving the `tierIntro` prose `site/` reads out of the generated report; rejected: keeping `proofs/ledger/` committed per family; keeping `proofs/ledger/*.md` and `docs/benchmarks.md` PR-checked on every proof PR; replacing `docs/benchmarks.md` with a stub pointer to `/benchmarks`).

Evidence: 11 of 17 (65%) recent merge-queue drops were `merge_conflict` on proof PRs; across local agent transcripts, `benchmarks/lean-proofs.json` caused 30 conflicts (25 Claude, 5 Codex), `proofs/ledger/x86_64.md` caused 12, and `docs/benchmarks.md` caused 15 (following [kixel-ai/rind#2554](https://github.com/kixel-ai/rind/pull/2554), which eliminated `benchmarks/report.json`'s 36 conflicts by un-committing it).

Implementation guidance:
1. **Shard `benchmarks/lean-proofs.json` → `benchmarks/lean-proofs/`**:
   - Split into deterministic per-target/per-family JSON files (`benchmarks/lean-proofs/<target>/<family>.json`, e.g., `x86_64/sha2.json`, `aarch64/mlkem.json`, `portable/aes.json`, `shared.json`) plus a tiny `benchmarks/lean-proofs/meta.json` holding only the last full replay's `inputs` digest (updated only by full `admin/prove lean` / nightly `refresh-lean`).
   - Replace the global top-level `"checksum"` (which forced a line-2 conflict between every pair of proof PRs) with per-file deterministic canonical formatting (or per-file checksums computed only over that shard) and update `.github/CODEOWNERS` from `/benchmarks/lean-proofs.json` to `/benchmarks/lean-proofs/`.
   - Update `admin/lean_dependencies.py`, `admin/bench-report`, `admin/ledger`, `admin/prove`, `admin/lean-modules`, `quest.toml`, `.github/workflows/prove.yml`, and `CONTRIBUTING.md`; delete the `admin/lean_dependencies.py --merge` conflict-merging band-aid once sharded.
2. **Un-commit generated `proofs/ledger/*.md` and render on the website**:
   - Keep `admin/ledger check` verifying all invariants (axiom provenance groups, `allowed-axioms.jsonl`, `tcb-allowlist`, `foundation-sources.toml`, signed `HUMAN_REVIEWED_FOUNDATIONS`, `sorry`/`native_decide`, quoted statements) offline without asserting committed markdown snapshots in `proofs/ledger/*.md`.
   - Add an `admin/ledger render --json` (or `--site`) command that `site/` calls at build time (matching `admin/bench-report render --site` after [kixel-ai/rind#2554](https://github.com/kixel-ai/rind/pull/2554)) to publish the TCB & Axiom Ledger and signed-foundation pages on the site (e.g., `/rigor/ledger` and `/rigor/reviews`), and update `site/src/lib/rigor.ts:94`, `docs/audit/overview.md`, and `proofs/docs/ledger.md` links accordingly.
   - Delete committed `proofs/ledger/*.md` and remove `proofs/ledger/*.md` from `admin/prove`'s `lean_proof_files` exclusion if obsolete.
3. **Decouple PRs from regenerating `docs/benchmarks.md`**:
   - Extract the static `CPU tiers` prose paragraph that `site/src/lib/benchmarks.ts:307-309` currently scrapes from `docs/benchmarks.md` into a small source file (e.g., `benchmarks/tiers-intro.md` or `site/src/lib/benchmarks.ts`).
   - Change `admin/bench-report check` (and `[tests.bench]` in `quest.toml`) so ordinary proof/verdict PRs validate `benchmarks/verified*`, `benchmarks/lean-proofs/`, `benchmarks/hol-replays.json`, and `README.md` without failing on stale `docs/benchmarks.md` tables, while keeping `docs/benchmarks.md` committed and refreshed by `admin/bench-report render` on benchmark, build-cost, and release refreshes.
4. **Verify**:
   - Confirm `.github/CODEOWNERS` protects `/benchmarks/lean-proofs/`, `admin/lean_dependencies.py`, `admin/ledger`, and `admin/bench-report` (requires `@kixelated` approval per `CONTRIBUTING.md#signed-foundations`).
   - Run `admin/test-lean-dependencies`, `admin/ledger-test`, `admin/bench-report-test`, `admin/lean-verdicts-test`, `sh/site.sh`, and `just ci`.

## Related

- [Retire Axioms.lean monoliths and 3,987 guard_msgs pins](/quest/m0/proof-ergonomics/retire-axioms-guard-msgs-monoliths.md) - also reads/extends `benchmarks/lean-proofs*` (can land in either order)
- [Split monolithic AssemblyBoundary.lean into per-family boundary checks](/quest/m0/proof-ergonomics/split-assembly-boundary.md) - eliminates the other main proof merge-conflict file
- [Generate readable per-✓ audit pages on the website](/quest/m1/foundations/checkmark-audit-pages.md) - complementary website rigor/audit rendering
- [Populate clean-runner build-cost benchmarks and add local benchmark runner](/quest/m5/reproducible-build-cost-and-local-bench.md) - updates `docs/benchmarks.md` host headers and build-cost sections on benchmark/build-cost refreshes
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - regenerates `docs/benchmarks.md` before minor releases
