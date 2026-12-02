# [S] Release checks compare each published crate's API against its last crates.io version

## Goal

On every `release-plz` Release PR (including its bump-only fast path on `stable`) and every direct cut, `cargo-semver-checks` compares each published crate against its last released version on crates.io and fails when the proposed version bump does not match the API change, while allowing zero-bump `main -> stable` promotions (whose version bumps happen afterward in `release-plz` on `stable`) and verified adapter upstream-parity patch fixes.

Non-goal: modifying `sh/release-check.sh` or `just release-check`, which [release-gate](/quest/m0/release-checks/release-gate.md) deletes.

## Plan

Found by the re-review of [kixel-ai/rind#1039](https://github.com/kixel-ai/rind/pull/1039) in [kixel-ai/rind#1309](https://github.com/kixel-ai/rind/pull/1309). `sh/semver.sh` compares each crate only against the branch merge-base (`--baseline-rev`) and skips crates when any commit subject or `PR_TITLE` contains `!`. When a crate's version is bumped manually ahead of a release, `release-plz` can retain that version even after breaking API changes land (as happened on the 0.3.3 proposal).

- Run the crates.io proposed-version `cargo-semver-checks` gate on `release-plz` Release PRs (including the `stable` bump-only fast path) and on direct cuts (`release.yml` / manual first-release preflight), NOT on zero-bump `main -> stable` Promotion PRs (which intentionally carry the published manifest version until `release-plz` proposes the next bump on `stable`). Keep the separate accidental-break check (`cargo-semver-checks` denying breaking API changes) on `stable` patch backports.
- Compare each published workspace crate against its latest published crates.io version (`--baseline-version` / crates.io registry baseline) and verify the proposed `Cargo.toml` version satisfies the required semver bump (major / 0.x-minor for breaking changes, minor / patch for compatible changes), skipping newly published crates that have no prior crates.io release yet. A `!` commit marker alone never skips this check.
- Preserve patch releases for verified adapter upstream-parity fixes (`CONTRIBUTING.md:162`): removing an API that a `rind-<consumer>` adapter accidentally added beyond its upstream must ship as a patch release (since `sh/adapter-versions.sh` forbids bumping past the upstream version line). Carry the parity-fix exception from `sh/semver.sh` into the release-time check with explicit, narrow verification that any removed adapter item is absent from the matching upstream crate version (verified against `admin/adapter-api`, never waived by a bare `!` marker).
- Test with (1) a breaking `rind` API diff against a patch-only bump (must fail), (2) the same breaking `rind` diff against a 0.x minor bump (must pass), (3) a zero-bump `main -> stable` promotion carrying an intentional breaking change (must not be rejected before `release-plz` runs), and (4) a verified adapter parity removal at a patch bump (must pass).

## Required

- [release-gate](/quest/m0/release-checks/release-gate.md) - introduces `release-checks.yml`, `stable`'s bump-only fast path, and deletes `just release-check`

## Closes

- [#1381](https://github.com/kixel-ai/rind/issues/1381)
