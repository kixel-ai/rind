# [S] Publish x86_64-linux and aarch64-linux dev and proof shells to nix.kixel.quest

## Goal

Publish rind's `devShells.default`, `devShells.hol-light`, and `devShells.prove` closures for `x86_64-linux` and `aarch64-linux` to `https://nix.kixel.quest` after `main` pushes and on a periodic refresh schedule, enable flake substituters in CI via `.github/actions/nix`, and verify fresh-store substitution of all three shells on both architectures so lock bumps stop forcing cold Nix builds on CI runners and agent hosts.

Non-goals: publishing shells that include Intel SDE (`vg`, `sde`, `coverage`) to the public cache; running `nix-cache.yml` on self-hosted merge-queue runners or making it a merge gate; publishing generated proof artifacts (`.olean`s, HOL Light checkpoints, or `hol_axioms` statements).

## Plan

Decided 2026-12-13 (maintainer, `/quest-import` of [kixel-ai/rind#1894](https://github.com/kixel-ai/rind/issues/1894)): ✅ publish `devShells.default`, `devShells.hol-light`, and `devShells.prove` on `x86_64-linux` and `aarch64-linux` (rejected: `devShells.default` only; closing without publishing). All three shells use only open-source inputs on both Linux architectures; shells pulling Intel SDE stay out of the public cache.

- **`quest.toml`:** add `cache = ["devShells.default", "devShells.hol-light", "devShells.prove"]` under `[repo]`. `flake.nix` already sets `nixConfig.extra-substituters = ["https://nix.kixel.quest"]` and `extra-trusted-public-keys`.
- **`.github/actions/nix/action.yml`:** pass `extra-conf: accept-flake-config = true` (reconciling with [kixel-ai/rind#1875](https://github.com/kixel-ai/rind/pull/1875) if it lands first) so hosted CI workflows consult `nix.kixel.quest` instead of ignoring untrusted flake config.
- **`.github/workflows/nix-cache.yml`:** follow `kixel-ai/quest`'s `.github/workflows/nix-cache.yml` and `kixel-ai/rust2`'s multi-arch matrix pattern:
  - Triggers: `push` on `branches: [main]` (no `paths` filter so reused paths stay refreshed within the CI cache's 30-day expiry), a periodic `schedule` cron (picked at a quiet time), and `workflow_dispatch`.
  - `concurrency`: `group: nix-cache-${{ github.ref }}`, `cancel-in-progress: false` so uploads never abort mid-push.
  - Top-level `permissions: contents: read`; job-level `permissions: contents: read` and `id-token: write` for OIDC authentication against `kixel.quest`.
  - `publish` job with `if: github.ref == 'refs/heads/main'`, `timeout-minutes: 60`, `strategy.fail-fast: false`, and `matrix.runner: [ubuntu-24.04, ubuntu-24.04-arm]`.
  - Checkout (`persist-credentials: false`, pinned SHA matching the other workflows), run `./.github/actions/nix`, and run `nix develop --command quest cache push`, asserting the `quest: pushed N paths to public-ci` summary line and recording whether any paths were uploaded.
  - When `github.event_name != 'push' || steps.publish.outputs.uploaded == 'true'`, run a second `quest cache push` asserting `0 for public-ci to upload`, then verify fresh-store substitution of all three built shell profiles (`default`, `hol-light`, `prove`) via `nix copy --from https://nix.kixel.quest --to "$RUNNER_TEMP/fresh"` trusting only `nix.kixel.quest-2`'s public key.
  - Keep `nix-cache.yml` outside the merge queue (`queue.yml` / `queue-build.yml`).
- **Workflow guards:**
  - Add the workflow's `name:` to `.github/workflows/alert.yml` so `sh/alert.sh check` passes and failed `main` publishes alert Discord.
  - Add `nix-cache` to `skipped` in `sh/release-check.sh` (it publishes `main`'s Nix closures rather than checking a release PR branch) so `sh/release-check.sh --check` passes.
- **Verification:**
  - Locally: `just ci` passes (`gh`, `quest`, `shell`, `nix` — including `actionlint`, `sh/alert.sh check`, `sh/release-check.sh --check`, and `sh/pins.sh`), and `nix develop --profile ...` evaluates all three shells cleanly.
  - Live OIDC verification: `kixel-quest-cache` only accepts OIDC tokens from protected `main` runs, so the first `main` push after merge exercises both `ubuntu-24.04` and `ubuntu-24.04-arm` end-to-end (including the zero-upload second push and fresh-store substitution), and `alert.yml` alerts on any failure.

## Closes

- [#1894](https://github.com/kixel-ai/rind/issues/1894)

## Related

- [List flake.nix's Cargo.toml reads in quest.toml [repo] shell](/quest/m0/dev-speed/quest-toml-shell-inputs.md) - companion `quest.toml` `[repo]` update
- [kixel-ai/rind#1875](https://github.com/kixel-ai/rind/pull/1875) - also sets `accept-flake-config = true` in `.github/actions/nix/action.yml`
