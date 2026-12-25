# [M] Delete low-signal coverage, cloud-VM timing, Kani, and spec-fuzz workflows

## Goal

Delete the four low-signal/high-cost scheduled CI suites (`coverage.yml`, weekly `timing.yml`, `kani.yml`, and `spec-fuzz.yml`) along with `admin/coverage*`, `kani_harness.rs`, `sh/kani.sh`, `[tests.kani]`, `admin/spec-fuzz/`, and the `coverage` and `kani` Nix dev shells — saving ~6,569 scheduled job-min/mo (~110 hrs/mo), eliminating 70%-failing non-gating coverage alerts, and removing Kani from the PR gate on `rind/src/high/` — while keeping ad-hoc `rind-timing/`, `admin/timing`, and `devShells.timing` intact for manual bare-metal/Zen 5 measurements.

Non-goals: removing `rind-timing/` or `admin/timing` (kept for [ct-timing-zen5](/quest/m4/ct-timing-zen5.md)); weakening Lean `PanicFree` proofs, `admin/spec-tests`, Clippy panic lints, or deterministic CT verification.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit):

- **Coverage**: ✅ delete `coverage.yml`, `admin/coverage*`, `devShells.coverage`, and `/quest/m4/coverage-gate-blame.md` (rejected: weekly/manual-only coverage; keeping as-is). Non-gating, ~150 min/day (~4,500 min/mo), ~70% failure rate from `llvm-cov` merge nondeterminism; supersedes open PRs [kixel-ai/rind#2743](https://github.com/kixel-ai/rind/pull/2743) and [kixel-ai/rind#2759](https://github.com/kixel-ai/rind/pull/2759).
- **Marvin timing**: ✅ delete weekly `timing.yml` (~222 min/wk = ~963 min/mo on noisy shared cloud VMs) while keeping ad-hoc `rind-timing/`, `admin/timing`, and `devShells.timing` for bare-metal runs (rejected: deleting `rind-timing/` + `m4/ct-timing-zen5`; keeping weekly `timing.yml`). Preserves [ct-timing-zen5](/quest/m4/ct-timing-zen5.md) and open [kixel-ai/rind#2758](https://github.com/kixel-ai/rind/pull/2758); OAEP stays deterministically CT-verified by `ctgrind`, `ct-binsec`, `ct-sde`, `ct-vartime`, and Lean.
- **Kani**: ✅ delete `kani.yml` (~28 min/day = ~840 min/mo), `[tests.kani]` PR compile gate, `sh/kani.sh`, all 5 `kani_harness.rs` files, and the pinned `2025-11-21` nightly Nix `kani` shell (rejected: weekly-only Kani; keeping as-is). `proofs/docs/panic-freedom.md` already notes Kani's bounded (12–48B) checks never substitute for unbounded Lean `PanicFree` theorems, Clippy panic lints, and libFuzzer; supersedes the Kani portion of [kixel-ai/rind#2748](https://github.com/kixel-ai/rind/pull/2748).
- **Spec-fuzz**: ✅ delete `spec-fuzz.yml` (~61.5 min/wk = ~266 min/mo) and `admin/spec-fuzz/` (rejected: keeping as-is). Duplicates `prove.yml`'s `model-check`, Lean proofs, `admin/spec-tests/`, and `fuzz.yml`.

Implementation scope:

1. **Coverage**: delete `.github/workflows/coverage.yml`, `admin/coverage`, `admin/coverage-gate`, `admin/coverage-gate-test` (if present), `admin/coverage.allow`, `admin/coverage.baseline`, `devShells.coverage` in `flake.nix`, the `coverage` job in `.github/workflows/nightly.yml`, and `#[cfg_attr(coverage_nightly, coverage(off))]` attributes (plus `coverage_nightly` `check-cfg` entries in `Cargo.toml`/`build.rs`).
2. **Timing CI**: delete `.github/workflows/timing.yml` and remove `timing` from `.github/workflows/weekly.yml` (cron, `workflow_dispatch` options, job) and any `sh/test_nightly.py` / `sh/alert.sh` expectations. Keep `rind-timing/`, `admin/timing`, and `devShells.timing` untouched.
3. **Kani**: delete `.github/workflows/kani.yml`, `sh/kani.sh`, `rind/src/high/kani_harness.rs`, `rind/src/high/asn1/kani_harness.rs`, `rind/src/high/ecdsa/kani_harness.rs`, `rind/src/high/pkcs1/kani_harness.rs`, `rind/src/high/rsa/kani_harness.rs`, their `#[cfg(kani)] mod kani_harness;` declarations and `kani` `check-cfg` entries, `kani` from `.github/workflows/nightly.yml` (`batch` suites, `workflow_dispatch`, job, `verdicts` needs), `[tests.kani]` from `quest.toml`, `check:kani` from `sh/dispatch.sh`, and `kani`/`rust-kani`/`devShells.kani` from `flake.nix`. Update `proofs/docs/panic-freedom.md` to drop Kani references.
4. **Spec-fuzz**: delete `.github/workflows/spec-fuzz.yml` and `admin/spec-fuzz/`, and remove `spec-fuzz` from `.github/workflows/weekly.yml` and `quest.toml` path lists.
5. Update `sh/test_nightly.py`, `sh/alert.sh check`, `sh/release-check.sh --check`, and `docs/audit/` references; verify with `just ci`.

## Closes

- [kixel-ai/rind#1582](https://github.com/kixel-ai/rind/issues/1582)
- [kixel-ai/rind#2023](https://github.com/kixel-ai/rind/issues/2023)
- [kixel-ai/rind#2769](https://github.com/kixel-ai/rind/issues/2769)

## Related

- [Total hostile-input panic-freedom is machine-checked in Lean](/quest/m2/tcb/panic-freedom/README.md) - amended to retire supplemental Kani
- [Constant time holds on real Zen 5 and Zen 5c silicon](/quest/m4/ct-timing-zen5.md) - retains ad-hoc `rind-timing` and `admin/timing`
- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - drops `kani` from `nightly.yml` gating suites
- [kixel-ai/rind#2743](https://github.com/kixel-ai/rind/pull/2743) - superseded coverage patch PR
- [kixel-ai/rind#2759](https://github.com/kixel-ai/rind/pull/2759) - superseded coverage patch PR
- [kixel-ai/rind#2748](https://github.com/kixel-ai/rind/pull/2748) - Kani OAEP portion superseded
- [kixel-ai/rind#2758](https://github.com/kixel-ai/rind/pull/2758) - ad-hoc Zen 5 dudect PR (preserved)
