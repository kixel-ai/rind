# [XS] rind-digest, rind-aead, and rind-signature are on crates.io

## Goal

`rind-digest` 0.11.0, `rind-aead` 0.6.0, and `rind-signature` 3.0.0 are published on crates.io, release-plz publishes every later version through trusted publishing, and the README's adapter row no longer says "not yet published".

## Plan

[kixel-ai/rind#896](https://github.com/kixel-ai/rind/pull/896) landed the three crates with `release = false` in `.release-plz.toml`, since crates.io's trusted publishing cannot create a crate (CONTRIBUTING.md's Releases section). An agent cannot take the first step: it needs a crates.io token scoped to `publish-new` for each name, which only the maintainer's account can issue, and no automation can stand in for creating the crate.

- Publish only once rind 0.5.0 is on crates.io. rind-aead needs `rind::aead::Key: Clone` ([kixel-ai/rind#1227](https://github.com/kixel-ai/rind/pull/1227)), which rind 0.4.0 lacks, so its `cargo publish --dry-run` fails on main until then. At release PR [kixel-ai/rind#1212](https://github.com/kixel-ai/rind/pull/1212)'s head (`34fcc8051`), which moves all three crates to `rind = "0.5.0"`, `cargo publish --dry-run -p rind -p rind-digest -p rind-aead -p rind-signature` passes. Publishing the crates against 0.5.0 also avoids a first release pinned to the old rind.
- Before creating any token, run `cargo publish -p <crate> --dry-run` for each crate. rind-signature's own dry run fails until rind-digest is on crates.io, so check it together with rind-digest instead: `cargo publish --dry-run -p rind-digest -p rind-signature`.
- After the maintainer publishes: push each `<crate>-v<version>` tag at the commit it was published from, add each crate's trusted publisher for `release.yml` and the `publish` environment, turn on "require trusted publishing", then delete the three `release = false` entries from `.release-plz.toml` and the README's "not yet published".

## Waiting

- kixel-ai/rind: release PR [kixel-ai/rind#1212](https://github.com/kixel-ai/rind/pull/1212), or a later one, merges and publishes rind 0.5.0. Done when `cargo info rind --registry crates-io` shows 0.5.0.
- Maintainer (action): publish `rind-digest` 0.11.0, `rind-aead` 0.6.0, and `rind-signature` 3.0.0 by hand from `main`, in that order since `rind-signature` depends on `rind-digest`, with a short-lived `publish-new` token per crate, as CONTRIBUTING.md's Releases section describes; done when `cargo info rind-signature` finds 3.0.0.
