# [S] Fix armv7 ctgrind failure in rind-dimpl PEM key decoding

## Goal

`.github/workflows/ctgrind.yml`'s `armv7 (adapters, release)` job passes `rind-dimpl::it ctgrind::pem_signing` with no secret-dependent branches or memory accesses in `rind-dimpl`'s PEM private-key decoding.

Non-goals: weakening or skipping `ctgrind::pem_signing`, dropping `armv7` from `ctgrind`, or breaking `rind-dimpl`'s PEM compatibility with `dimpl`.

## Plan

Planned 2026-12-12 (maintainer, `/quest-plan`): ✅ fix the armv7 release `ctgrind` failure in `m0` (rejected: dropping). Observed failing on [run 49038532380](https://github.com/kixel-ai/rind/actions/runs/49038532380): Valgrind reported `Conditional jump or move depends on uninitialised value(s)` inside `base64ct::decoder::Decoder::perform_decode` (`src/encoding.rs:326`) called from `pem_rfc7468::decode` (`rind-dimpl/src/sign.rs:86`).

- Reproduce `rind-dimpl::it ctgrind::pem_signing` under `admin/ctgrind` on `armv7` release (and inspect `rind-rcgen`'s `base64ct` PEM tests on the same target to see whether the same LLVM lowering hits `rind-rcgen` too).
- Disassemble the offending `base64ct` decode sequence on `armv7` release to determine why LLVM emits a branch on the secret base64 bytes (for example, branch-folding in `base64ct` lacking an optimization barrier on 32-bit ARM, similar to the debug-mode note in `Cargo.toml:66-77`).
- Fix the root cause: either replace `pem_rfc7468` / `base64ct` in `rind-dimpl` (and `rind-rcgen` if also affected) with a minimal constant-time PEM/base64 decoder using `rind`'s `ct` barrier, or patch/report upstream per `CONTRIBUTING.md#upstream` while keeping `rind-dimpl`'s PEM behavior and zeroing tests (`rind-dimpl/tests/zeroing.rs`, `rind-dimpl/tests/it/provider.rs`) intact.
- Verify `armv7 (adapters, release)` passes cleanly under `admin/ctgrind` and `just ci` passes.

## Hosts

- linux - reproducing `admin/ctgrind` for `armv7` requires Linux with Valgrind and the armv7 cross toolchain
