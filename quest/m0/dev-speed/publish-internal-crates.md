# [XS] Publish rind-low on crates.io

## Goal

Perform the one-time manual crates.io `publish-new` bootstrap, git tagging, and crates.io trusted-publisher setup (with "require trusted publishing" enabled) for `rind-low` immediately after [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) lands, only from an exact commit carrying a passing release verification verdict (App-recorded `release-checks` verdict once [release-gate](/quest/m0/release-checks/release-gate.md) lands, or `just release-check` plus `sh/release-proved.sh` before it), so `release-plz` can publish future `rind` releases automatically through `.github/workflows/release.yml` without freezing releases.

Non-goals: publishing unpublished test/oracle crates (`rind-tests`, `rind-oracles`), bypassing `release-checks` verification on the uploaded commit, or storing any long-lived crates.io API token.

## Plan

Per `CONTRIBUTING.md#releases`, crates.io trusted publishing cannot create a brand-new crate, so `rind-low` must have its first version (matching `rind`'s version in lockstep) published once by hand from `main` using a short-lived `publish-new`-scoped token (revoked immediately after), its `rind-low-v<version>` tag pushed, and `release.yml` + `publish` environment configured as its trusted publisher with "require trusted publishing" turned on.

Because a manual `cargo publish` bypasses `release.yml`'s `publish` environment gate, verify that the exact source commit SHA being uploaded passes the active release verification gate before running `cargo publish`: the App-recorded `release-checks` verdict (and strict `prove` verdict) once [release-gate](/quest/m0/release-checks/release-gate.md) has landed, or `just release-check` plus `sh/release-proved.sh` (`CONTRIBUTING.md#releases`) if bootstrapping before `release-gate` lands.

Complete this right after [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) merges and before merging the next `release-plz` release PR that bumps `rind`. If [extract-rind-low](/quest/m0/dev-speed/extract-rind-low.md) is skipped at its measurement gate, delete this quest via `quest rm` in the same PR.

## Waiting

- Maintainer (action): verify the exact source commit SHA passes the active release verification gate (App-recorded `release-checks` verdict once `release-gate` lands, or `just release-check` plus `sh/release-proved.sh` before it), publish `rind-low`'s initial lockstep version from that commit with a short-lived `publish-new` crates.io token, push its `rind-low-v<version>` tag, configure `release.yml` (`publish` environment) as its trusted publisher with "require trusted publishing" enabled, and revoke the token; verify with `cargo info rind-low` on crates.io and confirm trusted publishing is active in crates.io settings

## Required

- [Extract rind/src/low into a single internal rind-low crate](/quest/m0/dev-speed/extract-rind-low.md) - creates `rind-low` on `main`
