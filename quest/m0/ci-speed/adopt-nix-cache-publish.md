# [XS] Publish the Nix cache through Quest's reusable workflow

## Goal

`.github/workflows/nix-cache.yml` publishes every output in `[repo] cache` through `kixel-ai/quest/.github/workflows/nix-cache-publish.yml`, on both architectures, with no rind-specific publishing steps left.

Non-goals: changing which outputs `[repo] cache` lists, or `.github/actions/nix`, which other workflows still use.

## Plan

Decided 2026-12-25 (`/quest-import` triage): ✅ adopt the reusable workflow once the cache accepts it (rejected: closing the issue and maintaining rind's ~50-line copy).

1. **Workflow**: replace the `publish` job's matrix and steps with a call to `kixel-ai/quest/.github/workflows/nix-cache-publish.yml@<40-character SHA> # <tag or main>`, which `sh/pins.sh` accepts.
   - Keep the file name, which the cache Worker requires, and the workflow name `nix-cache`, which `alert.yml`, `admin/ci-cost.py`, and `sh/release-check.sh` match.
   - Keep the `main` guard, the job's `contents: read` and `id-token: write`, the concurrency group, the weekly schedule, and the `Cargo.toml` and `proofs/lean-toolchain` triggers, which Quest's sample caller omits.
   - Pass `verify: ${{ github.event_name != 'push' }}`.
2. **Triggers**: drop `.github/actions/nix/**` from the workflow's `paths:` and from `test_nix_cache` in `sh/test_affected.py`, which enforces the exact list.
3. **Outputs**: `[repo] cache` in `quest.toml` already lists the four outputs checked today (`default`, `hol-light`, `prove`, and `nanoda`) and the other seven. Confirm it still does.

The check that a second push uploads nothing goes away: it tests Quest's publisher, not rind.

Verify with `just check` and `just ci`. After landing, dispatch `nix-cache.yml` once on `main`, which sets `verify: true`, and confirm that both architectures publish and verify: [kixel-ai/quest#2582](https://github.com/kixel-ai/quest/pull/2582) merged before any real push had gone through the shared workflow.

## Waiting

- kixel-ai/dotfiles: step 1 of https://github.com/kixel-ai/dotfiles/issues/1580 deploys `packages/cache` with https://github.com/kixel-ai/quest/pull/2582, so the Worker accepts the reusable workflow's `job_workflow_ref`. Wait for step 1 only, not for the issue to close, since its step 3 is the first migrated consumer run.
- kixel-ai/quest: a release after v0.39.33 includes the reusable workflow. Check with `gh api 'repos/kixel-ai/quest/contents/.github/workflows/nix-cache-publish.yml?ref=<tag>'`, or pin a full `main` commit SHA if the maintainer prefers not to wait for the daily 06:17 UTC release.

## Closes

- [#2888](https://github.com/kixel-ai/rind/issues/2888)
