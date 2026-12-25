# [M] Require CT coverage or public-only allowlist for every low/ assembly symbol

## Goal

Generalize `admin/check-vg-traces` into `admin/check-ct-coverage` using `low::abi`'s recursive assembly inventory so `just ci` fails whenever any `low/` assembly symbol (VG or non-VG) lacks either an audited-ISA constant-time proof (`_SAFE` / Sail / Kraken), a verified `ctgrind`/`ct_sde_*`/`ct_qemu_*`/`ct_binsec_*` test, or an explicit `PUBLIC_ONLY` allowlist entry.

Non-goals: replacing `admin/ct-vartime` (variable-time instruction & MCDT scans), weakening `admin/ct-binsec --check`, or changing any assembly implementation.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ generalize VG-only trace enforcement to all `low/` assembly symbols once `low::abi`'s recursive inventory lands, replacing `AGENTS.md:10`'s prose-only CT-test requirement with a mechanical gate (rejected: limiting CI enforcement to `admin/import-vg` routines only).

Implementation scope:

1. **Inventory every `low/` assembly symbol:**
   - Reuse the recursive `low::abi` symbol inventory from [recursive-abi-inventory-vg](/quest/m2/recursive-abi-inventory-vg.md) (covering `asm_call!`, `naked_asm!`, and `global_asm!` roots across `x86_64`, `aarch64`, and `arm`).
2. **Generalize `admin/check-vg-traces` → `admin/check-ct-coverage`:**
   - Preserve every VG check from [drop-testing-mirror](/quest/m0/ci-diet/drop-testing-mirror.md) (`TRACED`, `CTGRIND`, `GROUNDED` verified against `benchmarks/lean-proofs.json`, and `ctgrind.yml` `x86_64-sde` coverage; if `drop-testing-mirror` has not yet merged, extract cleanly alongside or after it without regressing `admin/testing`).
   - Require every remaining `low/` assembly symbol to appear in exactly one of:
     - `PROVEN_CT`: backed by an audited-ISA CT proof (`s2n-bignum` `_SAFE` theorem verified by `admin/prove-bytes`, Sail CT theorem, or Kraken CT theorem—never ungrounded VG/RindIsa alone);
     - `TRACED` / `CTGRIND` / `BINSEC`: backed by an existing Rust test function (`ct_sde_*`, `ct_qemu_*`, `ct_binsec_*`, or marked `ctgrind` test) that `ctgrind.yml` executes;
     - `PUBLIC_ONLY`: explicitly documented public-input-only routines (e.g., signature verification, public-key checks, non-secret utilities) with a one-line reason per symbol.
   - Fail on unlisted symbols, stale entries naming removed symbols or missing tests, or ungrounded entries placed in `PROVEN_CT`.
3. **Wire into `quest.toml` and `sh/dispatch.sh`:**
   - Run `admin/check-ct-coverage` alongside `admin/ct-binsec --check` in the PR-tier task covering `rind/src/low/`, `admin/import-vg`, `benchmarks/lean-proofs.json`, and `.github/workflows/ctgrind.yml`, with self-tests verifying rejection of an uncovered symbol and stale allowlist entries.
4. **Verify:** run `just ci` (`testing` / replacement task, `rs`, `shell`, `quest`).

## Required

- [Make low::abi inventory recursive and route VG/AVX-IFMA roots through asm_call!](/quest/m2/recursive-abi-inventory-vg.md) - supplies the complete recursive `low/` assembly symbol inventory

## Related

- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - extracts `admin/check-vg-traces` that this generalizes
- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - clarifies `AGENTS.md`'s CT-coverage prose
