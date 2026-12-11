# [XS] Publish rind-low on crates.io

## Goal

Perform the one-time manual crates.io `publish-new` bootstrap, git tagging, and crates.io trusted-publisher setup (with "require trusted publishing" enabled) for `rind-low` immediately after [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) lands, only from an exact commit carrying a passing `release-checks` verdict, so `release-plz` can publish future `rind` releases automatically through `.github/workflows/release.yml` without freezing releases.

Non-goals: publishing unpublished test/oracle crates (`rind-tests`, `rind-oracles`), bypassing `release-checks` verification on the uploaded commit, or storing any long-lived crates.io API token.

## Plan

Per `CONTRIBUTING.md#releases`, crates.io trusted publishing cannot create a brand-new crate, so `rind-low` must have its first version published once by hand from `main` using a short-lived `publish-new`-scoped token (revoked immediately after), its `rind-low-v<version>` tag pushed, and `release.yml` + `publish` environment configured as its trusted publisher with "require trusted publishing" turned on.

Because a manual `cargo publish` bypasses `release.yml`'s `publish` environment gate, verify that the exact source commit SHA being uploaded has a passing App-recorded `release-checks` verdict (and passing `prove` verdict) before running `cargo publish`.

Complete this right after [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) merges and before merging the next `release-plz` release PR that bumps `rind`.

## Waiting

- Maintainer (action): verify the exact source commit SHA has a passing `release-checks` (and `prove`) verdict, publish `rind-low`'s initial version from that commit with a short-lived `publish-new` crates.io token, push its `rind-low-v<version>` tag, configure `release.yml` (`publish` environment) as its trusted publisher with "require trusted publishing" enabled, and revoke the token; verify with `cargo info rind-low` on crates.io and confirm trusted publishing is active in crates.io settings

## Required

- [Extract rind/src/low into a single internal rind-low crate](/quest/m0/dev-speed/extract-rind-low.md) - creates `rind-low` on `main`
