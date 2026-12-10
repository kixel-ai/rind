# [M] Adopt quest.toml task caching for local and merge-queue checks

## Goal

Add a root `quest.toml` declaring content-addressed `quest test` tasks for `rind`'s check modules (Rust workspace tests and lints, quick repository lints, and secondary modules) so passes verified by agents cache locally under `~/.cache/quest/tasks` and skip redundant reruns in `.github/workflows/queue-build.yml` once `kixel-ai/quest` ships cross-host task caching.

Non-goals: weakening `admin/test-scope.toml` coverage or `cargo vet` / constant-time / proof checks; changing the `Build aarch64 Linux` merge-queue requirement; duplicating `mbx` remote compile caching ([queue-mbx-remote-cache](/quest/m0/queue-mbx-remote-cache.md)).

## Plan

Verified state on `main`:

- `rind` has no `quest.toml`; `just check` and `just ci` call `sh/dispatch.sh` (1,075 lines) using diff-based module selection with no content-addressed pass cache, so `.github/workflows/queue-build.yml` (`Build` and `Build aarch64 Linux`) reruns every selected test and lint module from scratch even when an agent already passed the exact same inputs.

Implementation guidance:

- Author a root `quest.toml` defining `[tests.<name>]` tasks for:
  - `workspace = "cargo"` host tests/lints (running `cargo nextest` with `--cargo-profile test-fast`, fused `RUSTC_WORKSPACE_WRAPPER=clippy-driver`, `CARGO_BUILD_WARNINGS=deny`, and valid JUnit XML output so per-crate passes cache cleanly),
  - quick repository hygiene/lint modules (formatting, `admin/test-scope` completeness, shell/nix/toml/doc checks),
  - secondary modules (`site`, `python`, `dart`, `openssl`, `wasm`, `cross`, `msrv`) assigned to their existing tiers (`pr`, `gate`, `nightly`) with accurate `paths`, `inputs`, and `exclude` patterns.
- Preserve local `just check` fast primitive scoping (`admin/test-scope.toml`) where it saves substantial inner-loop work, while making `just ci` and `.github/workflows/queue-build.yml` run through `quest test` so local agent passes and merge-queue runs share identical task digests.
- Verify local content-addressed hits (`quest test` reporting `cached (hit)` on unchanged reruns and cleanly invalidating on Rust, lockfile, `flake.lock`, and script edits), and ensure all declared tasks emit valid JUnit XML compatible with cross-host reuse once `kixel-ai/quest`'s `quest/m0/ci/task-cache-remote.md` lands and the `quest` flake input is bumped.
- Measure before and after wall and CPU time on (a) a non-code/quest edit, (b) a single-crate edit, and (c) a warm cached rerun, and record the numbers in the PR body.

## Related

- [Inherit runner remote mbx cache and add mbx to aarch64 in queue-build.yml](/quest/m0/queue-mbx-remote-cache.md) - companion compile-cache fix for `queue-build.yml`
- [CI stops making PRs wait](/quest/m0/ci-speed/README.md) - parent CI velocity epic
- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - aligns `quest.toml` path inputs with nightly batching
