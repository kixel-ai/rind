# [S] Opt audited deterministic nightly tasks into the task cache

## Goal

Audit all 11 uncached `nightly`-tier tasks in `quest.toml`, close missing input declarations on deterministic tasks, opt the verified deterministic subset into `cache = true` (keeping network, Git-base, and unlocked tasks uncached), and prove both cache hits and targeted-input invalidation locally and across consecutive scheduled `Check` runs.

Non-goals: caching network-dependent, Git-base-diffing, or unlocked tasks; removing deliberate uncached verification lanes (`--no-cache` / `--no-local-cache`); changing what any task tests.

## Plan

Settled decision:
- ✅ Audit and opt in the full verified deterministic subset in one pass (rejected: small pilot only, close/defer).

Audit of all 11 uncached `nightly`-tier tasks in `quest.toml`:
- **Keep uncached (non-hermetic):**
  - `patch`: `sh/patch.sh` runs `cargo generate-lockfile`, resolving floating `kixel-ai/rind-patch` commits over the network.
  - `site`: `sh/site.sh` reads crates.io's index and published adapter READMEs over the network (`site/src/lib/registry.ts`) and checks links against repo-wide file deletions.
  - `fixtures`: `admin/build-cost-fixtures/{rind,rustls}/` have no committed `Cargo.lock` and resolve unlocked crates.io dependencies.
  - `semver`: diffs each published crate's public API against Git history / merge-base.
- **Audit and close missing inputs before adding `cache = true`:**
  - `wasm`, `nostd`: add missing `rind/src/`, `rind/build.rs`, `thirdparty/`, and `clippy.toml` (as `inputs` or `paths`, preserving selection intent where `paths` vs `inputs` matters).
  - `structure`: add missing `rind/build.rs`, `Cargo.toml`, `Cargo.lock`, `flake.nix`, and `flake.lock` (`admin/structure` runs `cargo modules dependencies --no-externs --no-sysroot -p rind`).
  - `cross`, `msrv`, `vartime`: add missing `thirdparty/` and `sh/subshell.sh` (plus `clippy.toml` for `cross`), and for `msrv` also add the remaining `Cargo.toml` workspace members `check:msrv` compiles via `cargo check --workspace` (`admin/spec-tests/`, `admin/spec-fuzz/`, `admin/wasm-fixture/`) and verify coverage against `cargo metadata` workspace members in `sh/test-dispatch.sh` so future members cannot drift out of `msrv`'s key. Verify every input read by their non-default Nix subshells (`aarch64`/`armv7`, `msrv`/`msrv-*`, `ct-vartime`) is covered by `flake.nix`, `flake.lock`, and `[repo].shell` (or task `inputs`), and update `quest.toml`'s header comment to match `[tests.rs-extended]`'s subshell-keying precedent.
  - `adapters`: add missing `rind/build.rs`, `thirdparty/`, and `Cargo.toml`; verify whether `admin/adapter-api`'s probe-crate `cargo metadata` / `cargo doc` can run strictly offline/locked against `Cargo.lock` (pinning/locking if straightforward, or keeping `adapters` uncached if it still hits crates.io).

Verification:
- Locally prove the full cache cycle for each opted-in task: cold run -> same-key hit -> targeted edit to each newly closed input produces a cache miss (and revert).
- Run `just ci` locally (ensuring `sh/test-dispatch.sh` and `quest check` stay green).
- Confirm task-cache hits across two consecutive scheduled `Check` runs on `main` on the normal `public-async` runner (recording Quest task-cache hits separately from `mbx` compilation hits), sequencing live scheduled confirmation on `main` after [Verify Check and x86-cpu on public-async after the setup fixes](/quest/m0/nightly-green/public-async-remaining.md) confirms `check.yml` green on `public-async`.

## Closes

- [#2207](https://github.com/kixel-ai/rind/issues/2207)

## Related

- [Verify Check and x86-cpu on public-async after the setup fixes](/quest/m0/nightly-green/public-async-remaining.md) - confirms `check.yml` green on `public-async` before live scheduled cache-hit confirmation on `main`
- [One batched nightly entry point runs rind's scheduled suites and refreshes main -> stable promotion](/quest/m0/nightly-green/one-nightly.md) - batched scheduled `Check` execution that will reuse these cached nightly tasks
