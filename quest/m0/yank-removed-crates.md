# [XS] Yank removed crates still live on crates.io

## Goal

Audit every previously removed workspace crate that was published on crates.io (`rind-aead`, `rind-digest`, `rind-kem`, `rind-openmls`, `rind-rand-core`, `rind-signature`, and any other removed `rind-*` crates found in git history) and yank their published versions on crates.io (or publish a final deprecation note where appropriate) so users discovering `rind` after the announcement do not install dead crates.

Non-goals: unpublishing (crates.io does not support deletion) or touching active published crates in `Cargo.toml`.

## Plan

Promoted 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ move from `m4` into `m0` as a `0.6.0` release blocker so dead removed crates are yanked on crates.io before `rind 0.6.0` ships (rejected: leaving dead crates live in `m4` until after `0.6.0`).

Observed 2026-12-21 (pre-announcement audit via crates.io API): exactly six removed crates have active (unyanked) versions on crates.io, while the other six removed crates (`rind-acvp`, `rind-fips`, `rind-openssl`, `rind-instant-acme`, `rind-python`, `rind-dart`) were never published:
- `rind-aead`: `0.6.0`
- `rind-digest`: `0.11.0`
- `rind-kem`: `0.3.0`
- `rind-openmls`: `0.6.0`, `0.6.1`
- `rind-rand-core`: `0.10.0`, `0.10.1`, `0.10.2`
- `rind-signature`: `3.0.0`

- Before yanking, check recent crates.io downloads / reverse dependencies for those six crates so no active external consumer breaks unexpectedly (publish a deprecation note if any crate has active dependents, otherwise yank every listed version).
- Run `cargo yank --version <ver> <crate>` for each selected version using a short-lived crates.io yank token (revoked immediately after), and verify via the crates.io API that every yanked version reports `yanked: true`.

## Waiting

- Maintainer (action): yank every unyanked version of the removed `rind-*` crates on crates.io (`rind-aead`, `rind-digest`, `rind-kem`, `rind-openmls`, `rind-rand-core`, `rind-signature`, plus any other removed crate still unyanked) using a short-lived crates.io token and revoke the token afterward (agents do not hold crates.io publish/yank tokens). Check: crates.io API returns `yanked: true` for all versions of each removed crate.

## Related

- [Gate and ship rind 0.6.0 as the settled pre-1.0 API release](/quest/m0/unwedge-rind-0-6-0-release.md) - gated on yanking these removed crates before publishing `0.6.0`
