# [S] Release the previous-major RustCrypto adapters from the rustcrypto-prev branch

## Goal

`rind-digest` 0.10.x, `rind-aead` 0.5.x, and `rind-signature` 2.x (for `digest 0.10`, `aead 0.5`, and `signature 2`, which still dominate crates.io dependency trees) are published from the `rustcrypto-prev` branch, while `main` stays on the newest trait majors from [kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896).

## Plan

Planned with the maintainer on 2026-11-21 (`/quest-plan`): ✅ publish from a maintenance branch (rejected: workspace-excluded directories on `main`; waiting on `patch-shims`), the branching pattern settled in [rind-rustls-0.24](/quest/m2/adoption/rind-rustls-0.24.md).

Done: the `rustcrypto-prev` branch exists, cut from `main` at 4c2308310, and `main`'s READMEs and `MIGRATING.md` link it. Proposed, not landed: [kixel-ai/rind#1240](https://github.com/kixel-ai/rind/pull/1240) ports the three adapters onto the branch, with tests against the old upstream crates and READMEs that map versions to branches and list what rind cannot back, plus a backport of [kixel-ai/rind#1237](https://github.com/kixel-ai/rind/pull/1237)'s PEM fix for ctgrind. Until it merges, the branch holds none of the adapters those links promise, so it merges first, and release wiring below waits for it.

What remains is releasing from it. Decided 2026-11-29 (maintainer, `/quest-run`): ✅ extend `release.yml`, the `publish` environment, and crates.io's trusted publishers to `rustcrypto-prev` (rejected: hand publishing). `release.yml` runs only on `main` today, the `publish` environment deploys only from `main`, and crates.io trusts only that workflow, so all three change:

- `release.yml` runs on pushes to `rustcrypto-prev` too, with its `main`-only conditions (`github.ref == 'refs/heads/main'`) and the Proofs job's wait for a `prove` run on `main` widened to the branch; the Proofs job must still gate the release on the proofs of the code it publishes, which on this branch is rind 0.4.0's, already released from `main`.
- `prove.yml` runs on pushes to `rustcrypto-prev` and its full-run guard accepts the branch, so a merge there gets a complete proof run for the Proofs job to find rather than a targeted dispatch.
- The provenance step names `github.ref`, not `refs/heads/main`.
- `rustcrypto-prev` gets its own `.release-plz.toml` that releases only these three crates (every other package `release = false`), so a release PR there never touches rind or the other adapters. Once `publish` puts 3.0.0 on crates.io, release-plz's registry baseline for `rind-signature` is 3.0.0, which would flag 2.0.0's missing RSA signing as a breaking removal. So the first versions (0.10.0, 0.5.0, 2.0.0, already in the port's `Cargo.toml`) are not prepared by a release PR: the branch's `.release-plz.toml` sets `release_always = true` for the first run, so the first push there publishes them, the trusted workflow creating them as new versions of existing crates, and the setting is removed after. Later release PRs pass the published maintenance versions through `--registry-manifest-path`, so each crate's baseline is the latest release on its own line.
- The branch needs a ruleset in dotfiles' `bin/repo-settings` first, since a push there can then publish: its own cross-repo quest, listed in the PR's follow-ups and planned in that repository.
- Run `just release-check` on the branch's first release PR; its `ctgrind` dispatch passes once [kixel-ai/rind#1240](https://github.com/kixel-ai/rind/pull/1240)'s PEM backport is on the branch.

Each crate's first version is published by hand by [publish](/quest/m2/rustcrypto/publish.md), which creates the crate names; 0.10.0, 0.5.0, and 2.0.0 are then new versions of existing crates, which trusted publishing can create.

## Waiting

- Maintainer (action): once `publish` has created the three crates, add `rustcrypto-prev` to each crate's trusted publisher on crates.io (workflow `release.yml`, environment `publish`) and to the `publish` environment's deployment branches, since only the maintainer's account can; done when `release.yml`'s run on the branch publishes without a token.

## Required

- [publish](/quest/m2/rustcrypto/publish.md) - the crates must exist on crates.io before a trusted-publishing release can add versions to them
