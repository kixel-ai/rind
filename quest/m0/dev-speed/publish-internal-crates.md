# [XS] Publish new internal rind workspace crates on crates.io

## Goal

Perform the one-time manual crates.io `publish-new` bootstrap, git tagging, and crates.io trusted-publisher setup (with "require trusted publishing" enabled) for each newly introduced published internal crate (`rind-core`, `rind-asm-x86_64`, `rind-asm-aarch64`, `rind-asm-arm`, `rind-sym`, `rind-ec`, `rind-rsa`, `rind-pq`, `rind-protocols`) so `release-plz` can publish future `rind` releases automatically through `.github/workflows/release.yml`.

Non-goals: publishing unpublished test/oracle crates (`rind-tests`, `rind-oracles`), or storing any long-lived crates.io API token.

## Plan

Per `CONTRIBUTING.md#releases`, crates.io trusted publishing cannot create a brand-new crate, so each new published internal crate must have its first version published once by hand from `main` using a short-lived `publish-new`-scoped token (revoked immediately after), its `<crate>-v<version>` tag pushed, and `release.yml` + `publish` environment configured as its trusted publisher with "require trusted publishing" turned on.

Complete this before merging the next `release-plz` release PR that bumps `rind` to a version depending on the new internal crates.

## Waiting

- Maintainer (action): publish each new internal crate's initial version from `main` with a short-lived `publish-new` crates.io token, push its `<crate>-v<version>` tag, configure `release.yml` (`publish` environment) as its trusted publisher with "require trusted publishing" enabled, and revoke the token; verify with `cargo info <crate>` on crates.io and confirm trusted publishing is active in crates.io settings for every crate listed in `Goal`

## Required

- [Split rind mid and high layers into family crates behind the rind facade](/quest/m0/dev-speed/split-rind-family-crates.md) - finalizes the exact list of new published internal crates on `main`
