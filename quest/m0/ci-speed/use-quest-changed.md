# [S] Replace sh/changed.sh with quest changed

## Goal

rind resolves a branch's base and changed paths with `quest changed` alone: `flake.lock` pins a Quest that has it, every caller uses it, and `sh/changed.sh` is gone, with `just ci` and the `hol-replays` check still passing.

Non-goals: changing which tasks a diff selects, beyond Quest's own base order.

## Plan

Decided 2026-12-25 (`/quest-import` triage): ✅ bump the pin and migrate the callers in one PR (rejected: an inline fix, since the bump also moves nixpkgs; waiting for the next routine bump).

1. **Bump**: `nix flake update quest`, to [kixel-ai/quest#2579](https://github.com/kixel-ai/quest/pull/2579) (`0e0ebdc8`) or later. `check.yml` builds Quest from this pin, so the bump and the callers land together.
   - `nixpkgs` follows Quest's and moves too. Check that every dev shell still evaluates, and that `packageManager` in `site/package.json` and `site/deploy/package.json` matches the new Bun. The last bump, [#2861](https://github.com/kixel-ai/rind/pull/2861), had to change both and `hol-light-pkg`.
   - `benchmarks/hol-replays.json` digests the text of `flake.nix`'s `hol-light-pkg`, not nixpkgs. Leave that text alone if the shells evaluate. If it must change, rerun the six recorded proofs as `proofs/docs/hol-light.md` describes; the file then needs `@kixelated`'s approval (`.github/CODEOWNERS`).
   - Once [#2877](https://github.com/kixel-ai/rind/pull/2877) lands, swole builds with Quest's nixpkgs as well. Compare `swole fingerprint` before and after, and report any change in the PR.
2. **Migrate** every caller:
   - `sh/ci.sh`: `quest changed --merge-base "$base"`.
   - `sh/dispatch.sh`: the merge base, the path list, and the comment on `files()`.
   - `sh/semver.sh`: the merge base and the path list.
   - `sh/affected.py`: drop `sh/changed.sh` from `ORCHESTRATION`.
   - `sh/test-semver.sh`: stop copying `changed.sh` into the fixture, which has no `quest/` or `quest.toml`; `quest changed main` needs neither.
   - `sh/test-dispatch.sh`: stop copying `changed.sh` there too. Its `quest` stub records every call and its `gh` stub names a stacked PR's parent, so have the `quest` stub pass `changed` to the real Quest unrecorded, keeping the test that the parent is the base.
   - [foundation-single-source-and-ratchet](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md): name `quest changed --merge-base` in its Plan.
3. **Delete** `sh/changed.sh`.

An empty base argument still means none. `quest changed` puts `$QUEST_LAND_BASE` and then `$GITHUB_BASE_REF` ahead of the PR lookup, which `sh/changed.sh` ignored; accept that order. `just check` and `just fix` now need `quest` on the host PATH, as `just ci` does: let a missing one fail them, and have CONTRIBUTING.md's Quest paragraph name them.

Verify with `just check`, `just ci`, `sh/test-semver.sh`, `sh/test-dispatch.sh`, and `python3 admin/hol-replays-test`. On a branch with a renamed, a deleted and an untracked file, compare the old script's paths with the new command's before deleting it.

Open PRs that also edit `sh/dispatch.sh`: [#2807](https://github.com/kixel-ai/rind/pull/2807), [#2796](https://github.com/kixel-ai/rind/pull/2796), [#2793](https://github.com/kixel-ai/rind/pull/2793), [#2699](https://github.com/kixel-ai/rind/pull/2699), [#2682](https://github.com/kixel-ai/rind/pull/2682).

## Closes

- [#2876](https://github.com/kixel-ai/rind/issues/2876)
