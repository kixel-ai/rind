# [S] Release checks compare each published crate's API against its last crates.io version

## Goal

`.github/workflows/release-checks.yml` runs `cargo-semver-checks` for each published crate against its last released version on crates.io and fails when the proposed version bump does not match the API change, regardless of `!` commit markers or manual version pre-bumps.

Non-goal: modifying `sh/release-check.sh` or `just release-check`, which [release-gate](/quest/m0/release-checks/release-gate.md) deletes.

## Plan

Found by the re-review of [kixel-ai/rind#1039](https://github.com/kixel-ai/rind/pull/1039) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `sh/semver.sh` compares each crate only against the branch merge-base (`--baseline-rev`) and skips crates when any commit subject or `PR_TITLE` contains `!`. When a crate's version is bumped manually ahead of a release, `release-plz` can retain that version even after breaking API changes land (as happened on the 0.3.3 proposal).

- Add a release-time `cargo-semver-checks` step in `release-checks.yml` (and in the `stable` bump-only fast path if manifest versions change) that compares each published workspace crate against its latest published crates.io version (`--baseline-version` / crates.io registry baseline) and checks that the proposed version in `Cargo.toml` satisfies the required semver bump (major/0.x-minor for breaking changes, minor/patch for compatible changes).
- Do not skip the check on `!` markers: verify the actual proposed version number against the detected API diff, while skipping newly published crates that have no prior crates.io release yet.
- Test with a simulated breaking API diff against a patch-only version bump (must fail) and against a minor bump on 0.x (must pass).

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - introduces `release-checks.yml` and deletes `just release-check`

## Closes

- [#1381](https://github.com/kixel-ai/rind/issues/1381)
