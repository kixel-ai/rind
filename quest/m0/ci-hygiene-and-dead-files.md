# [S] Filter Nix cache pushes, fix CI guardrails and remove dead admin files

## Goal

Land the mechanical CI, Nix, and dead-file fixes identified in the repository audit: add `paths:` filtering to `.github/workflows/nix-cache.yml` so doc-only merges stop spinning up x86_64/arm64 hosted runners, add explicit `timeout-minutes` to workflows not owned by pending runner-migration quests (and add a CI check exempting reusable-workflow `uses:` jobs), pin `cargo install --locked cargo-fuzz` in `.github/workflows/fuzz.yml`, delete dead `admin/picture.png`, and retire or CI-test `admin/audit-scope`.

Non-goals: dropping `ALGORITHMS.md` from `.github/workflows/prove.yml` `push.paths` (kept because `admin/prove-bytes:926-929` checks its inventory and `sh/release-proved.sh:45-62` reads `push.paths`), deleting `admin/queue-writes.py` while [queue-cold-targets](/quest/m0/dev-speed/queue-cold-targets.md) still uses it, resizing timeouts on jobs owned by [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md) or [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md), moving `sh/`/`admin/` into `tools/` ([unify-tools-and-thirdparty](/quest/m4/repo-layout/unify-tools-and-thirdparty.md)), rewriting root Markdown prose ([docs-diet](/quest/m1/docs-diet.md)), or removing `admin/upstream-report-drafts.md` ([upstream-reports](/quest/m5/upstream-reports.md)).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`): ✅ bundle the zero-ambiguity CI, Nix, and dead-file hygiene fixes into one fast `m0` PR, preserving `ALGORITHMS.md` in `prove.yml` `push.paths` and `admin/queue-writes.py` until their consumers no longer rely on them.

- **CI workflow guardrails:**
  - `.github/workflows/nix-cache.yml:4-5`: add a `paths:` filter covering `flake.nix`, `flake.lock`, `Cargo.toml`, `*/Cargo.toml`, `admin/*/Cargo.toml`, `quest.toml`, `proofs/lean-toolchain`, `.github/workflows/nix-cache.yml`, and `.github/actions/nix/**` so unrelated pushes to `main` skip Nix cache rebuilds.
  - Add measured `timeout-minutes` to non-migrating jobs currently defaulting to GitHub's 6-hour cap (`crate-attest.yml`, `ctgrind.yml`, `lints.yml`, `prove.yml` `select`, `release.yml`, `sanitizers.yml`), leaving jobs migrating under [public-async-remaining](/quest/m0/nightly-green/public-async-remaining.md) and [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md) (`bench.yml`, `build.yml`, `coverage.yml`, `miri.yml`, `x86-cpu.yml`) to be sized on their new runners. Add a check in `sh/pins.sh` (or `sh/alert.sh check`) requiring `timeout-minutes` on normal jobs while explicitly exempting reusable-workflow `uses:` jobs (`queue.yml`, `queue-pr.yml`) and the migrating workflows until those quests land.
  - `.github/workflows/fuzz.yml:77`: pass `--locked` and pin the `cargo-fuzz` version matching `spec-fuzz.yml:52`.
- **Dead `admin/` files:**
  - Delete `admin/picture.png` (157 KB, 0 references).
  - Either add a CI test for `admin/audit-scope` or delete it if superseded by `admin/audit` + `admin/ledger`.
- **Validation:** run `just ci`, `actionlint`, `sh/pins.sh`, `sh/test-dispatch.sh`, and `nix flake show` confirming `devShells.<sys>.{default,hol-light,prove}` still evaluate cleanly.

## Related

- [Cut root Markdown bloat and generate machine-checked algorithm tables](/quest/m1/docs-diet.md) - sibling docs diet quest
- [Derive crate/target/tier lists from metadata and deduplicate CI workflows](/quest/m4/repo-layout/metadata-and-ci-dedup.md) - broader CI deduplication
