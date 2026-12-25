# [M] Right-size nightly build and sanitizers matrices and drop 32 GiB digest loops

## Goal

Beyond [kixel-ai/rind#2762](https://github.com/kixel-ai/rind/issues/2762), cut ~7,500 scheduled job-min/mo (~125 hrs/mo) from `build.yml` and `sanitizers.yml` by moving slow/low-churn cross and sanitizer legs from nightly to weekly (while keeping `workflow_call` and `workflow_dispatch` defaulting to `full` so release checks run every leg), skipping redundant x86_64 `sh/cpu-tiers.sh --build-tests` runs on `windows-latest` and `ubuntu-latest nightly` (keeping `ubuntu-latest stable`, `ubuntu-24.04-arm`, and `macos-latest`), and deleting the 8 slow `digest_test_i_u_f_*` (4.84M iterations) and `digest_test_large_digest_*` (32 GiB) loops from `rind-aws-lc-rs/tests/aws-lc-rs/digest_test.rs`.

Non-goals: dropping any supported platform from weekly CI or release checks; dropping any aarch64 or Apple-silicon denied CPU tier from nightly `build.yml`; duplicating `windows-latest`/`i686-windows`/sharding work in [kixel-ai/rind#2762](https://github.com/kixel-ai/rind/issues/2762).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit): ✅ move exotic legs to weekly (keeping `workflow_call` and `workflow_dispatch` defaulting to `full` for release checks), skip redundant x86_64 `cpu-tiers` on `windows-latest` and `ubuntu-latest nightly` while keeping Linux x86_64 stable + Linux arm64 + macOS, and drop 32 GiB / 4.84M-iter `digest_test` loops (rejected: keeping all build/sanitizer legs nightly; keeping as-is).

Implementation scope:

1. **`build.yml` nightly vs weekly split (~-5,737 min/mo)**:
   - Add a `tier` (`nightly` | `weekly` | `full`) input to `.github/workflows/build.yml` defaulting to **`full` on both `workflow_call` and `workflow_dispatch`**, so `sh/release-check.sh --check` and [release-gate](/quest/m0/release-gate.md)'s `release-checks.yml` (which calls `build.yml` and `sanitizers.yml` directly with `tier: full`, never via `nightly.yml`) always run every leg.
   - Have `.github/workflows/nightly.yml` pass `tier: nightly` explicitly on its `build` and `sanitizers` calls, and `.github/workflows/weekly.yml` pass `tier: weekly` explicitly.
   - Keep **nightly**: `build` (`ubuntu-latest` stable, `ubuntu-24.04-arm`, `macos-latest`, `windows-latest`, `windows-11-arm`), `portable`, `armv7`, `wasm`.
   - Move to **weekly**: `android` (5 targets, ~120m/day), `ios` (~31m/day), `qemu` (`riscv64` + `s390x`, ~25m/day), `musl` (`x86_64` + `aarch64`, ~25m/day), and `build (ubuntu-latest, nightly)` (~23m/day).
2. **Eliminate redundant x86_64 `cpu-tiers` re-runs & 32 GiB digest loops (~-1,200 min/mo)**:
   - In `.github/workflows/build.yml`, skip `sh/cpu-tiers.sh --build-tests` **only** on `windows-latest` and `ubuntu-latest nightly` (redundant x86_64 rows), while **keeping** it on `ubuntu-latest` stable (all 8 x86_64 tiers), `ubuntu-24.04-arm` (both Linux aarch64 denied tiers: no-SHA3/SVE2/`sb` and no-crypto-ext), and `macos-latest` (Apple silicon DIT/`sb` barrier and no-crypto-ext tiers).
   - Delete `digest_test_i_u_f_{sha1,sha256,sha384,sha512}` and `digest_test_large_digest_{sha1,sha256,sha384,sha512}` in `rind-aws-lc-rs/tests/aws-lc-rs/digest_test.rs` (lines 256–389), which duplicate `rind-tests` streaming differential checks, NIST ACVP LDT (for SHA-2) / CAVP SHA-1 vectors, and Lean SHA-2 proofs across all 20 release targets.
3. **`sanitizers.yml` nightly vs weekly split (~-565 min/mo)**:
   - Add the same `tier` input defaulting to **`full` on both `workflow_call` and `workflow_dispatch`**, with `nightly.yml` passing `tier: nightly` (native x86_64 `asan (ubuntu-latest)` and `tsan`) and `weekly.yml` passing `tier: weekly` (`asan (ubuntu-24.04-arm)` and the `sh/cpu-tiers.sh` denied-tier ASan loop).
4. Update `sh/test_nightly.py` and verify `sh/release-check.sh --check` (gate by `inputs.tier`, never `github.event_name == 'schedule'`, so `partial()` stays green).

## Related

- [kixel-ai/rind#2762](https://github.com/kixel-ai/rind/issues/2762) - Windows/i686 split and leg sharding (complementary)
- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - `release-checks.yml` calls `build.yml` and `sanitizers.yml` with default `tier: full`
- [rind's release checks run in about 20 minutes on our runners](/quest/m4/release-checks-speed.md) - runner placement for release legs
