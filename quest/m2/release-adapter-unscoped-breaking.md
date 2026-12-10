# [S] A breaking commit that touches an adapter sets the adapter's next patch version

## Goal

A PR marked breaking with `!` that changes an adapter's files without a breaking change to the adapter's API (as when it follows a rind rename inside the adapter) sets that adapter's next patch version by hand in the same PR, so the next release-plz PR keeps it instead of proposing a version `sh/adapter-versions.sh` refuses.

## Plan

Found by [kixel-ai/rind#1555](https://github.com/kixel-ai/rind/pull/1555), the rind 0.6.0 release PR, which failed `check versions` in the merge queue: release-plz reads a commit's `!` as breaking for every crate it touches, so `feat(hpke)!:` ([kixel-ai/rind#1442](https://github.com/kixel-ai/rind/pull/1442)), which only renamed rind calls inside rind-rustls, rind-openmls, and rind-openssl, made it propose rind-rustls 0.24.0, rind-openmls 0.7.0, and rind-openssl 4.0.0. The versions were then set by hand after the fact.

- In `sh/semver.sh`, extend the existing check for an adapter marked with its own scope (its version must be newer than its latest release tag) to every adapter a branch changes while any subject carries `!`, scoped or not. Run it over `sh/adapter-versions.sh`'s adapter set, not only the published loop, so unpublished rind-openssl is covered too. Update STABILITY.md and CONTRIBUTING.md's Releases section to match.
- Test with a branch titled `feat(x)!:` that edits an adapter's source without bumping it (must fail) and with its patch version set (must pass).

## Waiting

- Maintainer: add this check, or keep fixing versions by hand when a release PR proposes them? Recommended: add it, since every rind minor release that renames an API adapters call repeats the queue failure.
