# [L] Extract integration tests and differential oracles into rind-tests

## Goal

Reduce the cost of compiling `rind` unit tests on everyday edits. Move public-API tests and their oracles into one unpublished workspace crate, `rind-tests`. Compile assembly ABI trampolines only for dedicated checks that exercise calls from both packages. Preserve vector, differential, platform and ABI coverage and leave the public API unchanged.

## Plan

Decided 2026-12-14 (maintainer, /quest-run): ✅ Collapse rind-tests + rind-oracles into a single unpublished rind-tests crate and apply the pre-start advisor's cfg(rind_abi_check) and workspace/CI contract fixes (rejected: keep two-crate split; start as written; drop quest).

### Test ownership

- Re-measure on current main after [the protocol removals](https://github.com/kixel-ai/rind/pull/1958). Compare `rind --lib` and `rind --lib --test` under the same test-fast Clippy build before and after extraction. Report wall time, CPU, peak RSS and test-fast disk use, including the cost of running both packages.
- Add `rind-tests` with `publish = false`. Omit `rust-version` so `check:msrv` on Rust 1.90 skips it. Keep `rind` and test libraries under `[dev-dependencies]` with their target guards. Symlink `rind-tests/build.rs` to `../rind/build.rs` and match `rind_backend` check-cfg entries.
- Move integration and public-API unit tests together. Keep one `tests/it/main.rs` binary and separate global-allocator binaries. Keep `crosschecks_curves.rs` and `crosschecks_pq.rs` intact. Use the existing family filters without adding oracle triggers to `sh/select.sh`. Leave only private-item tests and their dependencies in `rind`.
- Move `xwing_crosscheck` interop, altered-ciphertext and malformed-key checks through the public API. Keep deterministic `eseed` coverage in `rind` via `xwing_draft_vectors` and `hpke_pq_kem_vectors`.

### ABI checks

- Register `cfg(rind_abi_check)` with check-cfg. In `rind/src/lib.rs`, include it in the `extern crate std;` condition for non-test `rind_std` builds. In `rind/src/low/mod.rs`, gate `low::abi` and the trampoline form of `asm_call!` on `all(rind_abi_check, rind_std)` independently of `cfg(test)`. Use direct calls otherwise. Keep `every_routine_has_a_harness_call` and its source scan in ordinary unit tests outside the trampoline gate. Gate direct trampoline tests with the same ABI condition so ordinary unit tests still compile. Add targeted `#![allow(..., reason = "...")]` attributes in `rind/src/low/abi.rs` for the lints enforced by `clippy_wrapper`.
- Add a `pr`-tier `[tests.abi-check]` in `quest.toml` and dispatch it from `sh/dispatch.sh` for assembly, ABI harness, macro and build configuration changes, including future `rind-low/` paths. Cover `just ci`, nightly `check.yml` and both merge-queue jobs. Include `abi-check` in the ARM job's `CHECK_MODULES` filter in `.github/workflows/queue-build.yml`.
- Run `cargo nextest run -p rind -p rind-tests --tests --target "$(rustc --print host-tuple)"` with `CARGO_TARGET_<HOST>_RUSTFLAGS='--cfg rind_abi_check'` (uppercase host with hyphens converted to underscores). Derive any separate target directory from `cargo metadata`'s `target_directory` to respect mbx. Add explicit ABI runs to `.github/workflows/build.yml` for Windows (`win64`), macOS, aarch64 and armv7, using the actual target triple and preserving existing target flags and runners for cross builds.

### Workspace and platform coverage

- Update `admin/test-scope`'s `args`, `check`, binary discovery and map for both packages. Keep the rind-to-rind-tests dependency edge in `sh/select.sh --no-dependents-on-low` even when the family filter is empty. In `sh/dispatch.sh`, separate both packages from `rest` for filtered runs. Apply the same family filter to `-p rind -p rind-tests` in scoped `just check`. Include `rind-tests/` in `quest.toml`'s `scope`, `testing` and `cross` inputs and verify package selection for edits to either crate.
- Include `-p rind-tests` alongside `-p rind` in `sh/dispatch.sh`'s `check:cross`, `sh/cpu-tiers.sh`, `sh/qemu.sh`, `sh/armv7.sh`, `admin/coverage`, `admin/testing` and `.github/workflows/build.yml` (musl, i686-windows, ios and android). Point `task:rs-extended`'s `--features zeroize --test zeroing` at `rind-tests` with `zeroize = ["rind/zeroize"]`.
- Add `--exclude rind-tests` only to the `admin/ctgrind` adapters suite. In the unit suite, also run the moved unit tests with `__ctgrind = ["rind/__ctgrind"]` forwarded by `rind-tests`, keeping Wycheproof excluded. Include the moved tests in `.github/workflows/sanitizers.yml` for denied CPU tiers under ASan and for TSan, including `keys_shared_across_threads`.
- Audit `rind/tests` and package-specific invocations across the repository, including `sh/{miri,wasm,portable}.sh`, `fuzz/fuzzer/oracle.rs`, `rind-rustls/tests/hkdf.rs` and documentation. Fix relative `#[path]`, `CARGO_MANIFEST_DIR` and `include_bytes!` paths.
- Compare test names and counts per lane before and after the move. Check that an unmapped `rind/src/low/generic/zeroise.rs` edit runs both full suites. Verify an AES-GCM edit selects both vector and differential checks, and demonstrate that calls from `rind-tests` exercise the ABI trampoline in the dedicated run. Run `just check` and `just ci` and report the measurements.

## Related

- [Extract rind/src/low into a single internal rind-low crate](/quest/m0/dev-speed/extract-rind-low.md) - next step isolating `low` compilation from `mid`/`high` edits
