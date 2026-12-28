# [S] Unwedge rind 0.6.0 release notes, version state, and stable promotion

## Goal

Reconcile `rind`'s unpublished `0.6.0` manifest/changelog state so automated release tooling (`release-plz` / `stable` promotion) can publish `main` cleanly to crates.io as `rind 0.6.0` (folding every breaking change since `0.5.0` into `0.6.0`), with complete migration notes in `.release-plz.toml` and `docs/migrating/guide.md`, and verify a clean scheduled `nightly` + `weekly / prove` pass so `rind.kixel.me`'s `stale` state clears.

Non-goals: publishing to crates.io from a feature branch (publishing happens only from `main`/`stable` per `CONTRIBUTING.md`), building the `release-checks.yml` cutover owned by [release-gate](/quest/m0/release-gate.md), or refreshing the six-host benchmark report owned by [bench-report-refresh](/quest/m5/bench-report-refresh.md).

## Plan

Decided 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ publish `main` as `rind 0.6.0`, folding all breaking changes since `0.5.0` into `0.6.0` and merging the `0.7.0` migration notes into `0.6.0` once `nightly`/`stable` is green (rejected: skipping unpublished `0.6.0` to jump directly to `0.7.0`; holding all publishing until `release-gate.md` and pending removals `#3019`/`#3020` finish first).

Root cause: `crates.io` is still on `rind 0.5.0` (published 2026-12-05 via [#1212](https://github.com/kixel-ai/rind/pull/1212)). [#1555](https://github.com/kixel-ai/rind/pull/1555) (`ee602d557`, Dec 11) bumped `rind/Cargo.toml` to `0.6.0` (and 8 adapters), but its `release.yml` run ([48877247340](https://github.com/kixel-ai/rind/actions/runs/48877247340)) failed at `Proofs` (`sh/release-proved.sh`) and never published or tagged `0.6.0`. PR [#1830](https://github.com/kixel-ai/rind/pull/1830) was closed on Dec 25 under the mistaken belief `0.6.0` had shipped, and `release-pr.yml` ([51976884462](https://github.com/kixel-ai/rind/actions/runs/51976884462)) now logs `local version (0.6.0) > registry version (0.5.0)` / `the repository is already up-to-date`, opening zero release PRs while 1,067 commits pile up unreleased.

Implementation steps:
1. **Update `.release-plz.toml` and `docs/migrating/guide.md` for `rind 0.6.0`:**
   - Change `.release-plz.toml:32`'s version guard from `version == "0.7.0"` to `version == "0.6.0"` (keeping the note that Argon2id is gone, from [#3019](https://github.com/kixel-ai/rind/pull/3019)).
   - Audit **every** breaking (`!:`) commit since `rind-v0.5.0` (`git log rind-v0.5.0..HEAD --format="%h %s" | grep '!:'`) and ensure `.release-plz.toml` and `docs/migrating/guide.md` document a concrete `0.5 → 0.6` migration path for every public break — explicitly covering [#1958](https://github.com/kixel-ai/rind/pull/1958) (removed `blind_rsa`, `frost`, `oprf`, `vrf`, `spake2plus`, `opaque`), [#2513](https://github.com/kixel-ai/rind/pull/2513) (removed Ed448 and X448), [#2047](https://github.com/kixel-ai/rind/pull/2047) (HKDF `extract`/`expand` return keys directly instead of `Result`), [#1880](https://github.com/kixel-ai/rind/pull/1880), [#1972](https://github.com/kixel-ai/rind/pull/1972), [#1976](https://github.com/kixel-ai/rind/pull/1976), [#1979](https://github.com/kixel-ai/rind/pull/1979), [#2041](https://github.com/kixel-ai/rind/pull/2041), [#2645](https://github.com/kixel-ai/rind/pull/2645) (unless [#3019](https://github.com/kixel-ai/rind/pull/3019) removes Argon2id first), [#2699](https://github.com/kixel-ai/rind/pull/2699) (`kem::Plain` / generic `A: kem::Algorithm` `UnwindSafe` change), and [#3012](https://github.com/kixel-ai/rind/pull/3012) (`agreement::{X25519, ECDH_*}` and `hpke::{DHKEM_*, ML_KEM_*}` changed from `pub static` to `pub const`, breaking `core::ptr::eq`).
   - Add a `rind-rustls` `0.23.6` changelog entry/preprocessor note in `.release-plz.toml` surfacing `SECP384R1MLKEM1024` and the `rustls >= 0.23.49` minimum bump that [#2967](https://github.com/kixel-ai/rind/pull/2967) buried under `chore(deps):`.
2. **Unwedge `release-plz` / `CHANGELOG.md` for the unpublished `0.6.0` batch:**
   - Inspect why `release-plz update` reports `already up-to-date` (`rind/CHANGELOG.md` and the 8 adapter `CHANGELOG.md` files still hold the unpublished Dec 11 `0.6.0` / adapter sections from `#1555` with no matching git tags).
   - Fix the version/changelog state (or `release-pr.yml` / release procedure) so either `release-pr.yml` opens a fresh `0.6.0` release PR from `main` cleanly or `stable` promotion via [release-gate](/quest/m0/release-gate.md) publishes `0.6.0` once green, without stranding any of the 8 adapters (`rind-aws-lc-rs`, `rind-dimpl`, `rind-jsonwebtoken`, `rind-object-store`, `rind-rcgen`, `rind-ring`, `rind-rustls`, `rind-str0m`).
3. **Verify nightly/replay health:**
   - Confirm `sh/adapter-versions.sh`, `sh/semver.sh`, and `just ci` pass.
   - Confirm scheduled `nightly.yml` and `weekly.yml` (`prove` on `azure-x64` + `nanoda`) pass cleanly so `python3 admin/replay_status.py` leaves `"stale"` and `promote` opens the `stable` Promotion PR.

## Related

- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - moves publishing onto `stable`
- [Refresh the benchmark report before rind 0.6.0](/quest/m5/bench-report-refresh.md) - required before shipping `rind 0.6.0`
- Windows x64 OpenSSL AVX2 SHA-2 red-zone writes and unverified Windows PE/COFF scoping - resolved (Windows uses red-zone-free `.windows.s` variants derived from the ELF flavor, gated by `admin/check-windows-redzone`)
