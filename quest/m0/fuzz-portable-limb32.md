# [S] Replay fuzz corpora on 32-bit portable limbs

## Goal

Restore fuzz coverage of `low::generic::limb32` (P-256, P-384, and P-521, which ship on `wasm32` and all 32-bit portable targets) after [PR #3126](https://github.com/kixel-ai/rind/pull/3126) retired the `armv7` fuzz replay job, by building and replaying the fuzz targets on x86_64 with `--cfg rind_portable --cfg rind_limb="32"` in `.github/workflows/fuzz.yml` (covering all selected targets—including `keys`, `sign`, `verify`, `kx`, `hpke`, `rustls`, and `dimpl`—mirroring the retired `armv7` replay so hostile key decoding, point decompression, on-curve checks, and protocol wrappers on `limb32` are all hit), and updating `docs/audit/overview.md` to record that `limb32` is fuzz-replayed while Lean proofs remain out of scope per [#3140](https://github.com/kixel-ai/rind/issues/3140).

Non-goals: restoring a 32-bit ARM runner or `armv7` assembly, re-adding 32-bit portable Lean extraction/proofs (decided out of scope in `#3140`), or running 180-second live fuzzing loops under `limb32` (corpus replay `-runs=0` of both native and portable corpora is sufficient).

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ add x86_64 `--cfg rind_portable --cfg rind_limb="32"` fuzz replay (`#3226`) and keep `limb32` Lean proofs out of scope (`#3140`) (rejected: also restoring 32-bit portable Lean proofs; closing `#3226` without fuzz replay). Why: `wasm32` and 32-bit targets ship `low::generic::limb32`, and replaying the saved native and portable corpora on `ubuntu-latest` with `--cfg rind_portable --cfg rind_limb="32"` closes the fuzzing gap cheaply without adding a 32-bit runner or resurrecting a 32-bit Lean target.

Implementation steps:

1. **Build a dedicated `portable-limb32` target artifact and replay all selected corpora in `.github/workflows/fuzz.yml` and `sh/fuzz-batch.sh`:**
   - Check how `rind/build.rs` handles `--cfg rind_portable --cfg rind_limb="32"` (matching `sh/portable.sh` / `ctgrind.yml`'s `32-bit limbs` leg) so the build cleanly selects `low::generic::limb32` on `x86_64-unknown-linux-gnu`.
   - Add a `portable-limb32` matrix entry in `.github/workflows/fuzz.yml`'s `build` job that compiles all selected fuzz targets with `RUSTFLAGS="$(<sh/portable.rustflags) --cfg rind_limb=\"32\""` and uploads them as a separate `fuzz-targets-portable-limb32` artifact (covering `keys`, `sign`, `verify`, `kx`, `hpke`, `rustls`, `dimpl`, and the rest of the workspace targets without maintaining a brittle subset list).
   - Fix `sh/fuzz-batch.sh`'s tier-to-binary lookup (`inputs/fuzz-targets-${tier%%-*}` would strip `-limb32` from `portable-limb32` and silently replay the 64-bit-limb `fuzz-targets-portable` binary!): map tiers explicitly (or strip only `-sde*` suffixes) so `portable-limb32` resolves to `inputs/fuzz-targets-portable-limb32/$target` and replays both the saved portable and native corpora with `-runs=0` without calling `sh/fuzz-replay.sh` or running the 180s live-fuzz loop. Fail and upload crashing artifacts on any crash, timeout, or OOM.
2. **Add workflow test coverage, update audit docs, and validate:**
   - Add a regression test in `sh/test_nightly.py` (or a dedicated shell test) verifying that `portable-limb32` builds with `--cfg rind_limb="32"` into its own `fuzz-targets-portable-limb32` artifact and that `sh/fuzz-batch.sh` resolves `portable-limb32` to `inputs/fuzz-targets-portable-limb32` rather than `fuzz-targets-portable`.
   - Update `docs/audit/overview.md` to note that `limb32` curves are fuzz-replayed weekly across the fuzz suite while staying outside the Lean proof target set (`#3140`).
   - Run a local build + short corpus replay (`-runs=0` on seeds/corpora) of at least `keys`, `sign`, `verify`, and `kx` with `--cfg rind_portable --cfg rind_limb="32"` on x86_64 Linux to prove compilation and execution succeed, and pass `just ci`.

## Hosts

- linux - builds and replays `cargo fuzz` targets with libFuzzer/ASan
- x86_64 - runs the `--cfg rind_portable --cfg rind_limb="32"` replay build

## Closes

- [#3226](https://github.com/kixel-ai/rind/issues/3226)
