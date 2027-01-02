# [S] Move cookbook doctests into rind-tests and gate adapter no-default-features in rs

## Goal

Eliminate [PR #3061](https://github.com/kixel-ai/rind/pull/3061)'s full-workspace rebuilds on `docs/cookbook.md` edits and close the adapter `--no-default-features` merge-queue blind spot that caused [PR #3322](https://github.com/kixel-ai/rind/pull/3322) and [PR #3332](https://github.com/kixel-ai/rind/pull/3332):

1. **Move `docs/cookbook.md` doctests into `rind-tests` (`#3061`):**
   - Add a minimal `rind-tests/src/lib.rs` declaring `#![cfg_attr(target_os = "none", no_std)]` (so `admin/ctgrind thumbv6m` building `-p rind-tests --test thumbv6m` for `thumbv6m-none-eabi` continues to compile without `std`) and holding `#[cfg(all(doctest, feature = "ml-dsa"))] #[doc = include_str!("../../docs/cookbook.md")]` (keeping `rind` in `rind-tests`'s `[dev-dependencies]`), and delete `rind_cookbook_doctests` + `println!("cargo::rerun-if-changed={cookbook}")` from `rind/build.rs:81-89` and `rind/src/lib.rs:224-227`.
   - Remove `docs/cookbook.md` from `[tests.rs]`'s `paths` and `unit_inputs` in `quest.toml` (since `task:rs` runs only clippy and `nextest --tests`, never doctests) and map `docs/cookbook.md` to `rind-tests` strictly under `[tests.rs-extended]` (updating `sh/test_affected.py:224-227` so doctest-only inputs can belong to `rs-extended` alone), so a cookbook typo fix runs `cargo test -p rind-tests --doc` without rebuilding `rind` or running all of `rind-tests`'s differential/crosscheck tests.
   - Replace runtime `NonZeroU32::new(600_000).unwrap()` at `docs/cookbook.md:206` with `const { NonZeroU32::new(600_000).unwrap() }` and keep the PBKDF2 doctest fast in `test-fast` (or verify/document its wall time on portable hosts) without dropping compilation/execution coverage.
2. **Gate adapter `--no-default-features` clippy in `[tests.rs]` (`tier = "pr"`):**
   - Add unit-scoped host `cargo clippy --lib --locked --no-default-features` rows inside `sh/tasks/rs.sh` (not `rs-extended`, which is `tier = "nightly"` and never runs in the merge queue) for:
     - `rind-ring --no-default-features` and `rind-ring --no-default-features --features=alloc` (run only when `QUEST_UNITS` includes `rind-ring` or `rind`),
     - `rind-rustls --no-default-features` and `rind-rustls --no-default-features --features=tls12` (run only when `QUEST_UNITS` includes `rind-rustls` or `rind`).
   - Keep the bare-metal `x86_64-unknown-none` `[tests.nostd]` task on `tier = "nightly"`.
   - Prove with a negative check that the new `sh/tasks/rs.sh` rows fail on `#3287`'s tree (`356adc0d3c`, missing `#[cfg(feature = "alloc")]` on `rind-ring/src/der.rs:29`).

Non-goals: promoting full bare-metal `[tests.nostd]` (`x86_64-unknown-none`) to `tier = "pr"`, or duplicating site/docs polish (`cookbook.astro`, `platformsMarkdown()`, `/cookbook` links, `[wipe-proof]` anchor, `alloc` intra-doc links) tracked in [#3337](https://github.com/kixel-ai/rind/issues/3337).

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ move cookbook doctests into unpublished leaf crate `rind-tests` (deleting `rind_cookbook_doctests` and `rerun-if-changed` from `rind/build.rs` so prose edits never rebuild `rind` or adapters), and add unit-scoped host `--no-default-features` clippy rows for `rind-ring` and `rind-rustls` directly to `tier = "pr"` `sh/tasks/rs.sh` so the merge queue catches `#3287`-class breaks before landing (rejected: keeping cookbook doctests in `rind/src/lib.rs` with `quest.toml` path-splitting hacks; putting adapter clippy rows in nightly-only `rs-extended`; promoting full bare-metal `[tests.nostd]` to `tier = "pr"`).

Implementation steps:

1. **Move cookbook doctests to `rind-tests`:**
   - Create `rind-tests/src/lib.rs` with `#![cfg_attr(target_os = "none", no_std)]` and `#[cfg(all(doctest, feature = "ml-dsa"))] #[doc = include_str!("../../docs/cookbook.md")] pub mod cookbook {}` (or crate-level `#![cfg_attr(...)]` doc), remove `rind_cookbook_doctests` (including its `check-cfg` at `rind/build.rs:82`) from `rind/build.rs` and `rind/src/lib.rs:224-227`, and confirm `sh/tasks/rs-extended.sh` runs `cargo test -p rind-tests --doc` when `docs/cookbook.md` changes.
   - Remove `docs/cookbook.md` from `[tests.rs]` `paths`/`unit_inputs` and map it to `rind-tests` only under `[tests.rs-extended]` in `quest.toml` + `sh/test_affected.py`; verify a prose edit to `docs/cookbook.md` does not recompile `rind` or trigger `[tests.rs]`.
   - Fix `docs/cookbook.md:206` (`const { NonZeroU32::new(600_000).unwrap() }`) and check `docs/cookbook.md:177` top-level `use` consistency and PBKDF2 doctest wall time in `test-fast`.
2. **Add unit-scoped adapter `--no-default-features` clippy to `sh/tasks/rs.sh`:**
   - In `sh/tasks/rs.sh`, when `QUEST_UNITS` contains `rind-ring` or `rind`, run `cargo clippy --lib --locked -p rind-ring --no-default-features -- --deny warnings` and `--no-default-features --features=alloc -- --deny warnings`; when `QUEST_UNITS` contains `rind-rustls` or `rind`, run `rind-rustls --no-default-features` and `--no-default-features --features=tls12` with `-- --deny warnings`.
   - Check compatibility with open PR `#3328` (if landed) on `rind-tests` now having a `[lib]` target.
   - Run a negative check reverting `610684eec2` (`#3322`) locally to prove `sh/tasks/rs.sh` rejects `#3287`'s `rind-ring/src/der.rs` dead-code bug.
3. **Verify:**
   - Measure wall time added to `sh/tasks/rs.sh` when `rind-ring`/`rind-rustls` are affected vs unaffected.
   - Run `nix develop .#ctgrind-thumbv6m --command admin/ctgrind thumbv6m` to prove the new `rind-tests/src/lib.rs` still builds cleanly on `thumbv6m-none-eabi`.
   - Run `sh/test_affected.py`, `cargo test -p rind-tests --doc`, and `just ci`.

## Hosts

- linux - runs `cargo clippy`, `cargo test --doc`, `sh/test_affected.py`, and `just ci`
