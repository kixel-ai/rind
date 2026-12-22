# [XS] Remove dead COFFEE_LAKE_U0 CPU gate and duplicate x86_64 ChaCha20 match arm

## Goal

Remove the unused `COFFEE_LAKE_U0` / `coffee_lake_u0` CPUID flag across `rind/src/low/x86_64/cpu.rs`, `rind-cpuid/src/main.rs`, `admin/bench-report`, `admin/bench-report-test`, `admin/x86-cpus/*.json`, and `docs/compatibility.md` (keeping historical benchmark JSON backward-compatible if needed), and remove the dead duplicate match arm in `rind/src/low/x86_64/chacha20.rs:62-63`.

Non-goals: refactoring `rind::digest::Context::finish` ([kixel-ai/rind#2057](https://github.com/kixel-ai/rind/issues/2057), which needs a current streaming-only reproducer since `rind-bench`'s 32 B row calls one-shot `digest::digest` and [kixel-ai/rind#2096](https://github.com/kixel-ai/rind/pull/2096) already made `State::finish` borrow `&self`).

## Plan

Verified 2026-12-21 (pre-announcement audit): `COFFEE_LAKE_U0` (`rind/src/low/x86_64/cpu.rs:644, 839, 855-858`) is decoded from CPUID `0x0009_06ea` and tested only inside `cpu.rs` with zero dispatch callers anywhere in `rind`, while lowercase `coffee_lake_u0` still appears in `rind-cpuid/src/main.rs:22`, `admin/bench-report:1585, 1926`, `admin/bench-report-test:1135`, `admin/x86-cpus/*.json`, and `docs/compatibility.md`. Separately, `rind/src/low/x86_64/chacha20.rs:62-63` matches `(Some(vg), _, VG_MIN_LEN..)` immediately before `(Some(vg), _, 65..)` calling the exact same `cipher_vg(...)`.

- Delete `COFFEE_LAKE_U0` from `rind/src/low/x86_64/cpu.rs` and `coffee_lake_u0` from `rind-cpuid/src/main.rs`, `admin/x86-cpus/*.json`, and `docs/compatibility.md`.
- In `admin/bench-report` (lines 1585, 1926) and `admin/bench-report-test` (line 1135), remove `coffee_lake_u0` as a live CPU gate (ignoring unknown legacy keys when reading older `benchmarks/data/*.json` snapshots if any still contain it).
- Collapse the duplicate `(Some(vg), _, VG_MIN_LEN..)` / `(Some(vg), _, 65..)` match arms in `rind/src/low/x86_64/chacha20.rs:62-63` (confirming `VG_MIN_LEN` is no longer needed or still referenced by comments/tests).
- Verify `just check`, `just ci`, and `admin/bench-report-test` pass cleanly.
