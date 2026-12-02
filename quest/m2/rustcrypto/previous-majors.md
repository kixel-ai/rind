# [S] Release the previous-major RustCrypto adapters from the rustcrypto-prev branch

## Goal

`rind-digest` 0.10.x, `rind-aead` 0.5.x, and `rind-signature` 2.x (for `digest 0.10`, `aead 0.5`, and `signature 2`, which still dominate crates.io dependency trees) are published from the `rustcrypto-prev` branch, while `main` stays on the newest trait majors from [kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896).

## Plan

Planned with the maintainer on 2026-11-21 (`/quest-plan`): ✅ publish from a maintenance branch (rejected: workspace-excluded directories on `main`; waiting on `patch-shims`), the branching pattern settled in [rind-rustls-0.24](/quest/m2/adoption/rind-rustls-0.24.md).

Done: the `rustcrypto-prev` branch exists, cut from `main` at 4c2308310, `main`'s READMEs and `MIGRATING.md` link it, and [kixel-ai/rind#1240](https://github.com/kixel-ai/rind/pull/1240) (merged 2026-12-02) ported the three adapters onto it, with tests against the old upstream crates, READMEs that map versions to branches and list what rind cannot back, and a backport of [kixel-ai/rind#1237](https://github.com/kixel-ai/rind/pull/1237)'s PEM fix for ctgrind.

What remains is releasing from the branch. Decided 2026-11-29 (maintainer, `/quest-run`): ✅ extend `release.yml`, the `publish` environment, and crates.io's trusted publishers to `rustcrypto-prev` (rejected: hand publishing). Decided 2026-12-02 (maintainer, `/quest-run`, [comment](https://github.com/kixel-ai/rind/pull/1229#issuecomment-7331740702)): ✅ the first publish from the branch (0.10.0, 0.5.0, 2.0.0) goes through a hand-prepared `release-plz-` release PR on the branch, which the release gates recognize, with the release checks run on it and `release-pr` generation skipped until those versions exist (rejected: a bootstrap workflow; publishing by hand). It follows the model of [release-gate](/quest/m0/release-checks/release-gate.md): a `release-plz-*` pull request is a release pick in its branch's merge queue and runs `release-checks.yml` on its candidate, `release.yml` publishes the commit that lands, and nothing else gates a release. Today's `sh/release-proved.sh`, `release.yml`'s Proofs job, and `just release-check` are deleted there, so this quest widens none of them to the branch.

Why a release PR and not `release_always`: release-plz's baseline for `rind-signature` is its 3.0.0 on crates.io once [publish](/quest/m2/rustcrypto/publish.md) puts it there, which would flag 2.0.0's missing RSA signing as a breaking removal, so release-plz cannot compute these versions and they are already in the port's `Cargo.toml`. A push that is not a `release-plz-` PR's commit would skip both gates, and `release_always = true` for one push would run `release-pr` against the 3.0.0 baseline first and the release checks only after the versions are out. A `release-plz-` PR named by hand needs none of that: release-plz's own test for a release (`release_always = false`) is that the commit came from a `release-plz-` branch, and the gates read the same name.

On the branch (the work this quest leaves):

- Before the first release PR, port [release-gate](/quest/m0/release-checks/release-gate.md)'s workflow, script, and `justfile` changes to the branch, which was cut from `main` before them and so still has `release.yml`'s Proofs job and `sh/release-proved.sh`, which looks for a `prove` run on `main` that no branch commit has and would stop the release. The branch gets the port by hand, as with every fix there.
- `release.yml` runs on pushes to `rustcrypto-prev` too, with its `main`-only conditions (`github.ref == 'refs/heads/main'`) widened to the branch, and the provenance step names `github.ref`, not `refs/heads/main`. The deployment protection rule [release-gate](/quest/m0/release-checks/release-gate.md) adds to the `publish` environment covers the branch's commits the same way, and the environment's deployment branches add `rustcrypto-prev` (the Waiting item below).
- `.release-plz.toml` on the branch releases only these three crates (every other package `release = false`), so a release PR there never touches rind or the other adapters, and states `release_always = false` itself, never `true`: `main`'s value is already false and nothing here needs a window where it is not.
- `RISK.md` on the branch lists `release-plz-*` under `## Releases`, as `main`'s does, and the branch has a ruleset and merge queue in dotfiles' `bin/repo-settings` first, since a push there can then publish: its own cross-repo quest, listed in the PR's follow-ups and planned in that repository. Until the queue is live the branch's `.githooks/pre-push` runs `just ci`.
- First release PR: a branch `release-plz-first-maintenance-release` from `rustcrypto-prev`, whose commit sets the three changelog entries as release-plz would write them (`CHANGELOG.md` per crate, versions 0.10.0, 0.5.0, 2.0.0, already in `Cargo.toml`). Before opening it, `release-plz release --dry-run` on that commit must list the three versions as unpublished. The queue picks it, runs `release-checks.yml` on its candidate, and lands it only if both pass; `release.yml` on the push then publishes.
- `sh/release.sh` on the branch skips `release-plz release-pr` for that first commit and no longer after: a second commit on the branch, once `cargo info` finds the three versions, restores `release-pr` with `--registry-manifest-path` naming the published maintenance versions, so each crate's baseline is the latest release on its own line rather than `main`'s. Until then `release.yml` on the branch opens no release PR.

The root `README.md`'s adapter row says "not yet published" for both lines; [publish](/quest/m2/rustcrypto/publish.md) deletes it when the current majors are out, which must leave the previous majors' clause marked unpublished until the first release PR here lands.

Each crate's first version (0.11.0, 0.6.0, 3.0.0) is published by hand from `main` by [publish](/quest/m2/rustcrypto/publish.md), which creates the crate names; 0.10.0, 0.5.0, and 2.0.0 are then new versions of existing crates, which trusted publishing can create.

On rind 0.5.0: `main`'s crates cannot publish until rind 0.5.0 is on crates.io, since [kixel-ai/rind#1302](https://github.com/kixel-ai/rind/pull/1302) found `rind-aead` there needs 0.5's `Key: Clone`, from [kixel-ai/rind#1227](https://github.com/kixel-ai/rind/pull/1227). The branch's crates do not: they depend on `rind = "0.4.0"`, the published version, and #1240 built them against it with the `path` removed, and `cargo publish --dry-run -p rind-digest -p rind-aead -p rind-signature` on the branch at 29c0f2645 (the merge of #1240) passes against it, so none uses unreleased rind API. They wait on rind 0.5.0 only through `publish`, which creates the crate names. They also never get rind 0.5 or later; a fix in a later rind reaches them only as a rind 0.4.x release, a point to settle when one comes.

## Waiting

- Maintainer (action): once `publish` has created the three crates, add `rustcrypto-prev` to each crate's trusted publisher on crates.io (workflow `release.yml`, environment `publish`) and to the `publish` environment's deployment branches, since only the maintainer's account can; done when `release.yml`'s run on the branch publishes without a token.

## Required

- [publish](/quest/m2/rustcrypto/publish.md) - the crates must exist on crates.io before a trusted-publishing release can add versions to them
- [release-gate](/quest/m0/release-checks/release-gate.md) - the release-pick queue and `release-checks.yml` the first release PR goes through, and the gates it replaces
