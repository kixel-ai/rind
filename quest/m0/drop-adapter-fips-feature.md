# [S] Drop the adapter fips feature on main to unblock rind-rustls and rind-aws-lc-rs releases

## Goal

`rind-rustls` and `rind-aws-lc-rs` publish ordinary releases to crates.io again via `release-plz` (unblocking MoQ fixes such as multipath QUIC and `rind` 0.5.0), and local `just check` no longer runs Linux FIPS adapter builds, because both adapters drop their `fips` feature and optional `rind-fips` dependency on `main`.

Non-goal: deleting the standalone `rind-fips` crate or `rind-acvp` (tracked under the parked [FIPS epic](/quest/m4/fips/README.md)).

## Plan

Because `rind-fips` has `publish = false`, declaring `rind-fips = { version = "0.1.0", path = "../rind-fips", optional = true }` in `rind-rustls/Cargo.toml` and `rind-aws-lc-rs/Cargo.toml` prevents crates.io from accepting either adapter even for default features, forcing `.release-plz.toml` to set `release = false` on both. Those same `fips` features also caused `sh/dispatch.sh` to build and test both adapters with `--features fips` on Linux during scoped local `just check` runs ([kixel-ai/rind#1402](https://github.com/kixel-ai/rind/issues/1402)).

Decided 2026-12-02 (maintainer, `/quest-import`, settling [kixel-ai/rind#1333](https://github.com/kixel-ai/rind/issues/1333) and reversing the 2026-11-29 hold in [rustls-signatures](/quest/m4/fips/rustls-signatures.md)): ✅ drop the `fips` feature and `rind-fips` dependency from `rind-rustls` and `rind-aws-lc-rs` on `main` and re-enable crates.io publishing via `release-plz`, parking `quest/m4/fips/` until a consumer needs or funds FIPS 140-3 validation (git history preserves the adapter `fips` wiring if FIPS resumes; rejected: keeping the 2026-11-29 hold until `rind-fips` publishes; extracting separate unpublished `rind-rustls-fips` / `rind-aws-lc-rs-fips` crates on `main`, which duplicates ~200 `cfg(feature = "fips")` sites and keeps CI/maintenance cost; maintaining a drifting `fips` branch; publishing an unvalidated `rind-fips` 0.1.0; stripping `rind-fips` in a custom publish script).

- Remove `rind-fips` and the `fips` feature from `rind-rustls/Cargo.toml` and `rind-aws-lc-rs/Cargo.toml`, along with their `#[cfg(feature = "fips")]` code, `tests/fips.rs`, and `[package.metadata.rind.api]` `fips` skip entries. Update both adapters' `README.md` (and `MIGRATING.md` / `TESTING.md` / `CONTRIBUTING.md` where they describe the adapters' `fips` feature) to list `fips` under "What rind cannot back" until a validated module ships.
- Delete `release = false` for `rind-rustls` and `rind-aws-lc-rs` from `.release-plz.toml` so `release-plz` includes both adapters again.
- Remove the two Linux adapter `--features fips` blocks from `sh/dispatch.sh` (lines 604 to 618) and any corresponding workflow steps in `.github/workflows/` that build `rind-rustls` or `rind-aws-lc-rs` with `--features fips`, leaving `rind-fips` / `rind-acvp` intact behind their existing explicit path filters.
- Verify `cargo publish --dry-run -p rind-rustls` and `cargo publish --dry-run -p rind-aws-lc-rs` resolve cleanly (using the released `rind` floor or workspace check as appropriate), `just ci` passes on Linux, and a scoped `just check` on a private edit in `rind/src/mid/` runs no adapter FIPS builds.

## Related

- [FIPS epic](/quest/m4/fips/README.md) - parked on 2026-12-02 until a consumer needs or funds validation

## Closes

- [#1333](https://github.com/kixel-ai/rind/issues/1333)
- [#1402](https://github.com/kixel-ai/rind/issues/1402)
