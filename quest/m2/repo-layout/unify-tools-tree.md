# [L] Unify sh/ and admin/ into tools/ with shared Python package and full shellcheck

## Goal

Merge `sh/` (47 scripts) and `admin/` (65+ scripts and helper trees) into one domain-organized `tools/` directory (`tools/ci/`, `tools/ct/`, `tools/prove/`, `tools/import/`, `tools/bench/`, `tools/lib/`), replace all extensionless Python `SourceFileLoader` / `runpy` import workarounds with proper `.py` modules under `tools/lib/`, standardize Python script tests under a single `pytest` runner, and extend `shellcheck` in `just check` / `just ci` to every `.sh` script under `tools/`.

Non-goals: rewriting Bash scripts in Python or splitting the 4 giant monoliths (`dispatch.sh`, `prove`, `bench-report`, `hol-axioms`) — those splits follow immediately in dedicated quests so the move diff stays clean and reviewable.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan`): ✅ unify `sh/` and `admin/` into `tools/` after `quest-task-cache`, `group-workspace-crates`, `docs-and-brand`, and `thirdparty-and-proof-metadata` land, replace `SourceFileLoader`/`runpy` hacks with proper `.py` packages under `tools/lib/`, run all Python tool tests through `pytest`, and lint all shell scripts with `shellcheck` (rejected: leaving `sh/` and `admin/` split, or porting Bash tooling to Python).

Implementation guidance:

1. **Domain grouping under `tools/`:**
   - `tools/ci/` — `dispatch.sh`, `changed.sh`, `select.sh`, `backends.sh`, `select-jobs.sh`, `test-scope` (+ `test-scope.toml`), `semver.sh`, `adapter-versions.sh`, `adapter-api`, `prebuilt-deps`, `structure`, `audit`, `testing`, `scan-license`, `check-upstream-license` (+ `upstream-licenses.toml`), `coverage`, `coverage-gate` (+ `coverage.allow`, `coverage.baseline`), `pins.sh`, `alert.sh`, `cooldown.sh`, `powerset.sh`, `portable.sh`, `armv7.sh`, `armv7-tiers.sh`, `cpu-tiers.sh`, `qemu.sh`, `wasm.sh`, `miri.sh`, `ios-simulator.py`, `openmls.sh`, `patch.sh`, `python.sh`, `dart*.sh`, `openssl*.sh`, `site.sh`, `fuzz-*.sh`, `release*.sh`, `cargo-publish.sh`, `crate-*.sh`, `provenance.sh`, `attest-existing-crate.sh`, `pypi-unpublished.sh`.
   - `tools/ct/` — `ctgrind`, `ctgrind.supp`, `ct-vartime` (+ `ct-vartime.toml`), `ct-binsec`, `ct-sde`, `ct-qemu`, `ct-qemu-plugin.c`, `timing`, `esp32s3-poly1305`, `esp32s3-sha256-layout` (+ `.py`).
   - `tools/prove/` — `prove`, `hol-axioms` (+ `.toml` / `.ml`), `prove-bytes`, `apple-bytes`, `vg-bytes`, `vg-binding` (+ `vg-citations.toml`), `vg-cosim-runner.rs`, `{simd,neon,avx512}-vectors.rs`, `ledger`, `proof-quotes`, `kernel-replay.lean`, `test-hol-axioms.lean`, `test-assembly-axioms.lean`, `assembly-wrapper-bindings`, `prove-fork-dependents`, `dalek-closure`, `lean-translations`, `lean-modules`, `memory-budget`, `windows-shell` + `windows/`.
   - `tools/import/` — `regenerate`, `upstream`, `import-*`, `sync-vectors`, `sync-acvp`, `p{256,384,521}-precomp`, `parse-asm/`, `aes-gcm-x86/`, `chacha20poly1305-x86/`, `avx-ifma/`.
   - `tools/bench/` — `bench-report`, `bench-select.sh`, `build-cost`, `x86-cpu`, `x86-cpus/`.
   - `tools/lib/` — shared Python package (`.py` modules) imported cleanly by `tools/{ci,ct,prove,import,bench}/` scripts, removing every `importlib.machinery.SourceFileLoader` and `runpy.run_path` hack.
2. **Unify tests & linting:**
   - Consolidate `admin/*-test`, `admin/test-hol-axioms`, and `--self-test` tests into `tools/tests/` (or colocated `test_*.py`) discovered and run by one `pytest` invocation in `just check` / `just ci`.
   - Keep shell self-tests (`test-dispatch.sh`, `test-release-attestation.sh`, `test-semver.sh`) under `tools/ci/tests/` (or consistent `test-*.sh` naming).
   - Expand the `shellcheck` module in `tools/ci/dispatch.sh` from `sh/*.sh` to every shell script under `tools/` (fixing any pre-existing shellcheck findings in former `admin/` scripts, including `prove` and `windows-shell`).
3. **Update all callers and delete empty `sh/` and `admin/`:**
   - Update `justfile`, `quest.toml`, `.github/workflows/*.yml`, `.github/actions/*/action.yml`, `nix/*.nix` (`ct-qemu-plugin.c`, shell comments/hooks), `CONTRIBUTING.md`, `AGENTS.md`, `REVIEW.md`, and `docs/`.
4. **Validation:** run `just ci --all`, `shellcheck` across all `tools/**/*.sh`, `pytest` across all Python tool tests, `tools/ci/test-dispatch.sh`, `tools/ci/test-release-attestation.sh`, `tools/ci/test-semver.sh`, and `tools/prove/prove quotes`.

## Required

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - lands `quest.toml` dispatch wiring before moving `sh/` and `admin/`
- [Group workspace crates into adapters/, bindings/, fips/, and tools/crates/](/quest/m2/repo-layout/group-workspace-crates.md) - removes workspace crates and fixtures from `admin/` first
- [Consolidate documentation into docs/ and move brand assets to site/](/quest/m2/repo-layout/docs-and-brand.md) - removes brand assets from `admin/` first
- [Consolidate thirdparty/{forks,vectors} and move verified.toml into proofs/](/quest/m2/repo-layout/thirdparty-and-proof-metadata.md) - stabilizes `thirdparty/` and `proofs/verified.toml` paths before moving the scripts that read them
