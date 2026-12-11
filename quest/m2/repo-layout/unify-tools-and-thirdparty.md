# [L] Unify sh/ and admin/ into tools/ and consolidate thirdparty/ + proofs/verified.toml

## Goal

Merge `sh/` (47 scripts) and `admin/` (65+ scripts and helpers, leaving only `admin/logo.png` for already-published package URLs) into one domain-organized `tools/` tree (`tools/{ci,ct,prove,import,bench,lib}`), consolidate vendored forks under `thirdparty/forks/` (`s2n-bignum`, `blind-rsa-signatures`, `elliptic-curve`), consolidate vector corpora under `thirdparty/vectors/` (folding `acvp/` and `cavp-sha1/` underneath it), move `benchmarks/verified.toml` → `proofs/verified.toml`, replace extensionless Python `SourceFileLoader` / `runpy` import workarounds with proper `.py` modules under `tools/lib/`, make standalone Python tool tests `pytest`-collectable while keeping path/shell-scoped execution (keeping `test-hol-axioms` inside `prove bytes`), and extend `shellcheck` to every shell script under `tools/` — paying the one-time HOL Light + Lean proof-cache invalidation once instead of across multiple PRs.

Non-goals: splitting `flake.nix`, `dispatch.sh`, `prove`, `bench-report`, or `hol-axioms` (deferred unless concrete pain remains after `quest-task-cache` and these moves land), deleting `admin/logo.png`, moving `proofs/verified-garbage/` or `proofs/curve25519-dalek/`, or normalizing `rind/src/`'s internal layering.

## Plan

Settled 2026-12-11 (maintainer, `/quest-plan` + review): ✅ follow the review tiebreaker — drop the three monolith-split quests (`split-flake-nix`, `split-bash-monoliths`, `split-python-monoliths`) for now and combine all proof-key-invalidating moves (`thirdparty/s2n-bignum` → `thirdparty/forks/`, `benchmarks/verified.toml` → `proofs/verified.toml`, and `sh/` + `admin/` → `tools/`) into this single quest so HOL Light and Lean rerun once instead of three times; keep `admin/logo.png` in place; keep Python tool tests path- and shell-scoped (`test-hol-axioms` stays in `prove bytes`, never in plain `just check`) (rejected: 3 separate proof-cache invalidations; splitting monoliths before `quest-task-cache` settles; one global `pytest` invocation across all dev shells).

Implementation guidance:

1. **Domain grouping under `tools/` (retaining only `admin/logo.png` in `admin/` and removing empty `sh/`):**
   - `tools/ci/` — `dispatch.sh`, `changed.sh`, `select.sh`, `backends.sh`, `select-jobs.sh`, `test-scope` (+ `test-scope.toml`), `semver.sh`, `adapter-versions.sh`, `adapter-api`, `prebuilt-deps`, `structure`, `audit`, `testing`, `scan-license`, `check-upstream-license` (+ `upstream-licenses.toml`), `coverage`, `coverage-gate` (+ `coverage.allow`, `coverage.baseline`), `pins.sh`, `alert.sh`, `cooldown.sh`, `powerset.sh`, `portable.sh`, `armv7.sh`, `armv7-tiers.sh`, `cpu-tiers.sh`, `qemu.sh`, `wasm.sh`, `miri.sh`, `ios-simulator.py`, `openmls.sh`, `patch.sh`, `python.sh`, `dart*.sh`, `openssl*.sh`, `site.sh`, `fuzz-*.sh`, `release*.sh`, `cargo-publish.sh`, `crate-*.sh`, `provenance.sh`, `attest-existing-crate.sh`, `pypi-unpublished.sh`, plus shell self-tests (`test-dispatch.sh`, `test-release-attestation.sh`, `test-semver.sh`).
   - `tools/ct/` — `ctgrind`, `ctgrind.supp`, `ct-vartime` (+ `ct-vartime.toml`), `ct-binsec`, `ct-sde`, `ct-qemu`, `ct-qemu-plugin.c`, `timing`, `esp32s3-poly1305`, `esp32s3-sha256-layout` (+ `.py`).
   - `tools/prove/` — `prove`, `hol-axioms` (+ `.toml` / `.ml`), `prove-bytes`, `apple-bytes`, `vg-bytes`, `vg-binding` (+ `vg-citations.toml`), `vg-cosim-runner.rs`, `{simd,neon,avx512}-vectors.rs`, `ledger`, `proof-quotes`, `kernel-replay.lean`, `test-hol-axioms`, `test-hol-axioms.lean`, `test-assembly-axioms.lean`, `assembly-wrapper-bindings`, `prove-fork-dependents`, `dalek-closure`, `lean-translations`, `lean-modules`, `memory-budget`, `windows-shell` + `windows/`.
   - `tools/import/` — `regenerate`, `upstream`, `import-*`, `sync-vectors`, `sync-acvp`, `p{256,384,521}-precomp`, `parse-asm/`, `aes-gcm-x86/`, `chacha20poly1305-x86/`, `avx-ifma/`.
   - `tools/bench/` — `bench-report`, `bench-select.sh`, `build-cost`, `x86-cpu`, `x86-cpus/`.
   - `tools/lib/` — shared Python package (`.py` modules) imported cleanly by `tools/{ci,ct,prove,import,bench}/`, removing every `importlib.machinery.SourceFileLoader` and `runpy.run_path` hack. Update `tools/bench/bench-report`'s `collect --commit` probe to resolve both the new `tools/bench/bench-report` path and legacy `admin/bench-report` on archived pre-move commits.
2. **Consolidate `thirdparty/{forks,vectors}` and `proofs/verified.toml`:**
   - Move `thirdparty/s2n-bignum/` → `thirdparty/forks/s2n-bignum/`, `thirdparty/blind-rsa-signatures/` → `thirdparty/forks/blind-rsa-signatures/`, and `proofs/elliptic-curve/` → `thirdparty/forks/elliptic-curve/` (updating `proofs/lakefile.toml`, root `Cargo.toml` `exclude`, path dev-deps in `rind-oracles`/`rind-bench`/`rind-fuzz`, and `tools/import/{upstream,regenerate,parse-asm}`).
   - Move `thirdparty/acvp/` → `thirdparty/vectors/acvp/` and `thirdparty/cavp-sha1/` → `thirdparty/vectors/cavp-sha1/`. **Update `.gitattributes`** so `thirdparty/vectors/cavp-sha1/** -text` preserves NIST `\r\n` line endings (matching the old `thirdparty/cavp-sha1/** -text` rule).
   - Move `benchmarks/verified.toml` → `proofs/verified.toml`, updating `tools/prove/apple-bytes`, `tools/bench/bench-report`, `.github/workflows/prove.yml`, and `quest.toml` / `tools/ci/dispatch.sh`. Exclude `proofs/verified.toml` from `tools/prove/prove`'s Lean `rooted_hash` so status-only edits do not re-trigger Lean builds while retaining workflow triggers and Apple byte checks.
3. **Standardize tests & `shellcheck`:**
   - Make standalone Python tool tests `pytest`-collectable (`test_*.py`) while keeping dispatch path-scoped and shell-specific (e.g., `ct-vartime` tests stay in `nix develop .#ct-vartime`, and **`test-hol-axioms` stays invoked by `tools/prove/prove bytes`** where `<statements.json>` is generated — never run inside plain `just check`).
   - Expand `shellcheck` in `quest.toml` / `tools/ci/dispatch.sh` from `sh/*.sh` to every shell script under `tools/` (fixing pre-existing shellcheck findings in former `admin/` scripts, including `prove` and `windows-shell`).
4. **One-time proof cache invalidation (accepted):**
   - Moving `thirdparty/s2n-bignum` and `admin/prove*` changes `result_hash` and the Lean verdict key (`tools/prove/prove` hashes file paths and itself), triggering one full HOL Light + Lean rerun on `main` that `release-proved.sh` waits on. Schedule merging this PR away from a release window.
5. **Update all callers:**
   - Update `justfile`, `quest.toml`, `.github/workflows/*.yml`, `.github/actions/*/action.yml`, `flake.nix` (`ct-qemu-plugin.c`, comments/hooks), `CONTRIBUTING.md`, `AGENTS.md`, `REVIEW.md`, and `docs/`.
6. **Validation:** run `just ci --all`, `shellcheck` across all `tools/**/*.sh`, scoped `pytest` suites, `tools/ci/test-dispatch.sh`, `tools/ci/test-release-attestation.sh`, `tools/ci/test-semver.sh`, `tools/prove/prove quotes`, `tools/prove/prove bytes` (including `test-hol-axioms`), `tools/import/regenerate` fork-manifest check, and `cargo nextest run -p rind-acvp -p rind-aws-lc-rs`.

## Required

- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - lands `quest.toml` dispatch wiring before relocating `sh/` and `admin/`
- [Group workspace crates into adapters/, bindings/, fips/, and tools/crates/](/quest/m2/repo-layout/group-workspace-crates.md) - removes workspace crates and fixtures from `admin/` and finishes `m0/dev-speed` (`rind-tests`/`rind-oracles`) first
- [Consolidate documentation into docs/ and move wordmarks to site/](/quest/m2/repo-layout/docs-and-brand.md) - removes `wordmark*.svg` from `admin/` first
