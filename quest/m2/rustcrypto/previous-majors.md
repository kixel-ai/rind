# [S] Release the previous-major RustCrypto adapters from the rustcrypto-prev branch

## Goal

`rind-digest` 0.10.x, `rind-aead` 0.5.x, and `rind-signature` 2.x (for `digest 0.10`, `aead 0.5`, and `signature 2`, which still dominate crates.io dependency trees) are published from the `rustcrypto-prev` branch, while `main` stays on the newest trait majors from [kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896).

## Plan

Planned with the maintainer on 2026-11-21 (`/quest-plan`): ✅ publish from a maintenance branch (rejected: workspace-excluded directories on `main`; waiting on `patch-shims`), the branching pattern settled in [rind-rustls-0.24](/quest/m2/adoption/rind-rustls-0.24.md).

Done: the `rustcrypto-prev` branch exists, cut from `main` at 4c2308310; [kixel-ai/rind#1240](https://github.com/kixel-ai/rind/pull/1240) ports the three adapters onto it, with tests against the old upstream crates and READMEs that map versions to branches and list what rind cannot back. `main`'s READMEs and `MIGRATING.md` link the branch.

What remains is releasing from it. `release.yml` runs only on `main`, the `publish` environment deploys only from `main`, and crates.io trusts only that workflow, so publishing from the branch needs one of the two designs under Waiting. Whichever is chosen, `rustcrypto-prev` gets its own `.release-plz.toml` that releases only these three crates (every other package `release = false`), a ruleset in dotfiles' `bin/repo-settings` (it has none, so the branch has no merge queue or gate yet), and a `just release-check` on its first release PR.

Each crate's first version is published by hand by [publish](/quest/m2/rustcrypto/publish.md), which creates the crate names; 0.10.0, 0.5.0, and 2.0.0 are then new versions of existing crates, which trusted publishing can create.

## Waiting

- Maintainer: how `rustcrypto-prev` publishes. `release.yml`, the `publish` environment, and the crates.io trusted publishers name `main` today.
  - Extend them to `rustcrypto-prev` (Recommended) - releases stay automated and attested like `main`'s; the branch's ruleset must then protect it as `main` is, since a push there can publish
  - Publish by hand from the branch - nothing about who can publish widens; every release of the three crates stays a manual step the maintainer takes

## Required

- [publish](/quest/m2/rustcrypto/publish.md) - the crates must exist on crates.io before a trusted-publishing release can add versions to them
