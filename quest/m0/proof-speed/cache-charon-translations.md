# [S] Cache Charon extractions by Rust crate inputs

## Goal

Eliminate unconditional `charon cargo` runs in `admin/prove_lib/extract.py` when Rust inputs have not changed: cache Charon's `.llbc` (or direct Charon + Aeneas translation outputs) in `admin/prove_lib/cache.py` (local `~/.cache/rind/translations` plus `artifacts.kixel.quest` when configured), keyed on every input Charon reads — so Lean-only edits, fresh worktrees, and CI `prove / lean` `mode: push` runs skip all unchanged Charon + Aeneas extractions in under a second, while adding an explicit no-read cache-bypass setting for `mode: full` and `strict` in `.github/workflows/prove.yml` so weekly/strict runs bypass **both** local disk entries (`~/.cache/rind/translations`) and remote entries and always translate from source.

Non-goals: skipping Charon on `mode: full` or `strict` (either via local disk or remote cache), skipping local translation when any Rust source, workspace `Cargo.toml`, `Cargo.lock` dependency of `rind`, build script, effective `RUSTFLAGS`/Cargo profile env, checking wrapper, or extraction manifest changed, weakening `admin/prove key lean`, or changing Aeneas's `-sequential` single-domain execution.

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan`):
- ✅ Cache Charon extractions by Rust crate inputs through `admin/prove_lib/cache.py` and `artifacts.kixel.quest`, using the same crate-input fingerprinting pattern `admin/prove_lib/bytes.py` uses (root `Cargo.toml` + `rind_lock()` + `host.files_hash` + effective Cargo/RUSTFLAGS env), with an explicit no-read setting for `mode: full` and `strict` (rejected: continuing to run `charon cargo` unconditionally on every worktree and CI job).

Context & baseline: `admin/prove_lib/cache.py` currently caches only Aeneas (keyed on `.llbc`), noting that Charon is cheap once warm and would otherwise need to hash every file the build reads. In practice, fresh T3/quest worktrees and CI runners start with a cold `target/prove-<key>/` (and `bytes.py` already maintains a sound crate-input fingerprint via `rind_lock()` + `host.files_hash`), so Lean-only edits still launch `charon-driver` across all selected extractions. Note that `extract.translate`'s documented `199–252s` covers cold Charon + Aeneas together; measure **Charon-only** wall and CPU time on a fresh worktree with Aeneas cache hits as Step 1 to record the exact standalone saving.

1. **Measure Charon-only cold-worktree cost, then compute a complete, sound Charon input key per translation:**
   - First measure Charon-only wall and CPU time on a fresh worktree with warm Aeneas cache hits (`azure-x64` or `azure-arm`).
   - Hash every input Charon's Cargo build reads: resolved `charon` binary store path, `rustc -vV`, `aeneas -version`, `platform.system()` / `platform.machine()`, root `Cargo.toml` (covering `[profile.dev]` and `[patch]`), `rind/Cargo.toml`, `rind/build.rs`, `rind/src` (all tracked/unignored files via `host.files_hash`), `bytes.rind_lock()` (the exact transitive `Cargo.lock` closure of `rind`), `.cargo/config.toml` if present, effective `RUSTFLAGS` (inherited `os.environ.get("RUSTFLAGS")` when `translation.rustflags` is empty, plus `CARGO_ENCODED_RUSTFLAGS` and any `CARGO_PROFILE_*` env vars), `checking_wrappers()` output for the translation's manifest, `translation.triple`, `translation.charon(...)`, and `aeneas_options(translation)`.
   - On a cache hit for the combined Charon+Aeneas key (or a Charon `.llbc` key feeding the existing Aeneas cache), unpack directly into `OUT / f"lean-{translation.stem}"`, record `WROTE`, and skip `charon cargo` completely.
   - Keep the existing `cache.aeneas` `.llbc`-keyed lookup as the inner layer on a Charon key miss so Rust edits that don't alter `.llbc` still reuse Aeneas outputs.
2. **Enforce strict no-read bypass for `mode: full` and `strict`:**
   - Add an explicit setting (e.g. `RIND_PROVE_NO_TRANSLATION_CACHE=1`) in `admin/prove_lib/cache.py` and set it in `.github/workflows/prove.yml` for `mode: full` and `strict` (not tied to empty `ARTIFACT_CACHE_URL`, which developer hosts also leave unset). When set, bypass both local `~/.cache/rind/translations` reads and remote store reads so weekly full runs always run Charon and Aeneas from source even on persistent self-hosted runners.
3. **Verify cache soundness and speedup:**
   - Add invalidation and bypass tests in `admin/translation-cache-test` (`prove-test` suite) proving that: (a) editing root `Cargo.toml` (e.g. `[profile.dev]`), `rind/src/`, a `rind` dependency in `Cargo.lock`, effective `RUSTFLAGS`/`CARGO_PROFILE_*`, `proofs/extract/*.toml`, or a checking wrapper invalidates the Charon key; (b) editing a `.lean` proof file alone preserves it; and (c) `RIND_PROVE_NO_TRANSLATION_CACHE=1` ignores a pre-populated local cache entry.
   - Record before/after Charon-only wall and CPU time on a fresh worktree (Lean-only edit) on `azure-x64` or `azure-arm`, and verify `just ci` and `admin/translation-cache-test` pass.

## Hosts

- linux - verifies Charon/Aeneas translation caching and fresh-worktree speedup on `azure-x64` or `azure-arm`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-speed epic
- [Pin slean and run hybrid slean builds with stock Lean replay](/quest/m0/proof-speed/slean-hybrid-builds.md) - complementary Lean build speedup
