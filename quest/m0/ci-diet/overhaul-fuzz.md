# [M] Consolidate fuzz targets, trim fuzz-portable, and batch replay jobs

## Goal

Cut `.github/workflows/fuzz.yml` from 142 jobs (1,078 min/wk) to ~22 jobs (~300 min/wk, saving ~3,360 job-min/mo and ~1,800 LoC) while keeping full 20-minute fuzzing on all 10 hostile-input parser/protocol targets, full corpus replay across native + portable + architecture targets, and targeted portable fuzzing on arithmetic-heavy targets.

Non-goals: reducing fuzzing time on hostile-input parsers/protocols (`keys`, `verify`, `sign`, `hpke`, `oaep`, `kem`, `kx`, `rustls`, `dimpl`, `str0m`) or discarding saved `fuzz-portable-corpus-*` artifacts.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` test/CI audit, refined in review to preserve portable branch discovery on arithmetic targets): ✅ merge 13 Lean-proven fixed-primitive targets into 1 `symmetric_kdf` target, batch 92 replay jobs into 3–4 jobs, and replace 23×20m `fuzz-portable` with 1 portable job that replays both x86_64 and saved portable corpora across all targets plus short portable fuzzing on arithmetic-heavy targets (rejected: CI-only overhaul keeping 23 targets; keeping `fuzz.yml` as-is).

Implementation scope:

1. **Merge 13 fixed-primitive/Lean-proven fuzz targets into 1 `symmetric_kdf` target (~-265 min/wk = ~-1,147 min/mo, ~-1,650 LoC)**:
   - Keep dedicated 20m fuzzing on the 10 hostile-input parser/protocol targets: `keys`, `verify`, `sign`, `hpke`, `oaep`, `kem`, `kx`, `rustls`, `dimpl`, `str0m`.
   - Consolidate `sha2`, `sha3`, `hkdf`, `pbkdf2`, `legacy`, `aes_cbc`, `key_wrap`, `xchacha`, `sealer`, `cipher`, `aead`, `xwing`, and `argon2` (if still present after [kixel-ai/rind#2737](https://github.com/kixel-ai/rind/pull/2737)) into a single structured `fuzz/fuzzer/symmetric_kdf.rs` dispatcher testing differential parity against `aws-lc-rs`/RustCrypto oracles.
   - Update `fuzz/Cargo.toml`, `fuzz/build.rs`, `sh/fuzz-seed.sh`, and `fuzz/oss-fuzz/` (keeping `fuzz/oss-fuzz/build.sh` aligned with [oss-fuzz](/quest/m2/confidence/oss-fuzz.md) / [google/oss-fuzz#16607](https://github.com/google/oss-fuzz/pull/16607); sync `kixelated/oss-fuzz` if `#16607` is still open).
2. **Replace 23×20m `fuzz-portable` (475 min/wk) with 1 batched portable replay + targeted fuzz job (~20 min/wk, ~-1,970 min/mo)**:
   - Build all fuzz binaries once with `--cfg rind_portable`.
   - Restore **both** the `fuzz-corpus-*` (x86_64) artifacts AND the saved `fuzz-portable-corpus-*` artifacts (preserving portable-specific branch inputs that x86_64 corpus minimization would discard).
   - Replay both corpora across every target (`keys`, `hpke`, `oaep`, `rustls`, `dimpl`, `str0m` share identical parsing Rust with x86_64), and run a short 3-minute portable fuzzing pass (`-max_total_time=180`, saving updated `fuzz-portable-corpus-*` artifacts) on the 5 arithmetic-heavy targets (`kx`, `sign`, `verify`, `kem`, `symmetric_kdf`) whose portable limb/carry branches differ from x86_64 assembly.
3. **Batch the 92 tiny replay jobs into 3–4 jobs (~-55 min/wk = ~-238 min/mo, 88 fewer runner startups/wk)**:
   - Replace per-target matrices in `replay-aarch64`, `replay-armv7`, and `replay-x86_64-sde` with 1 job per arch/SDE tier (3–4 jobs total) looping over all targets in a single checkout and artifact download.
4. Verify with `sh/fuzz-replay.sh` locally (or a narrow `workflow_dispatch` of `fuzz.yml`) and `just ci`.

## Required

- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - avoids churning `TESTING.md` when removing 13 fuzz targets

## Related

- [rind runs in OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) - keep `fuzz/oss-fuzz/` aligned with `cargo fuzz list`
- [kixel-ai/rind#2737](https://github.com/kixel-ai/rind/pull/2737) - removes Argon2id (including `fuzz/fuzzer/argon2.rs`)
