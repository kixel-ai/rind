# [M] Pin slean and run hybrid slean builds with stock Lean replay

## Goal

Pin [`vjeux/slean`](https://github.com/vjeux/slean) (`v4.36.0-slean.1.27.0` or the latest `v4.36.0-slean.*` release) by SHA-256 in `flake.nix` (`.#prove`) and switch **proof-only** `Rind` / `RindGenerated` library builds in `admin/prove` (`proofs/` workspace) to `slean` with `SLEAN_PACK=0`, `SLEAN_CDN=0`, a dedicated `slean` `LAKE_CACHE_DIR`, and an isolated `slean` build directory that never overwrites stock `.lake/build` — while keeping stock `leanprover/lean4:v4.36.0` as the sole authority for:
- every non-repository dependency (`Mathlib`, `Aeneas`, `Kraken`),
- every linked checker executable (`rind-asm`, `vg-words`, `vg-cosim`, `vg-print`, `spec-server`, `model-check`, `portable-check`, `mcu-check`),
- every standalone checker workspace (`proofs/verified-garbage/` builds in `isa.py`/`vg.py`/`replay.py`'s `arm_pilot`, and `proofs/spec/`),
- every `lake.lean(["--run", ...])` checker driver and its transitive import closure (including `DropCheck.lean`, `Sha1HwCheck.lean`, `Sha1NohwCheck.lean`, and `Foundations/Isa/X86_64.lean` for `kraken_bytes`), built into a stock-owned build directory that `slean` never writes, and
- `admin/kernel-replay.lean`, `admin/olean-audit.lean`, `admin/check-bv-lrat` (`cake_lpr`), and `replay_fixtures()`.

Zero widening of the trusted computing base: every `.olean` `slean` produces is replayed declaration-by-declaration by stock Lean's kernel, and no native code, `lean --run` checker import, or un-replayed upstream `.olean` ever comes from `slean`.

Non-goals: compiling checker executables or `lean --run` checker imports with `slean`, trusting `slean`'s custom Rust kernel for `✓` verdicts or un-replayed upstream packages, touching `.#hol-light` or `.#vg`, sharing `/scratch/lake-cache/leanprover--lean4---v4.36.0` between stock Lean and `slean`, using `vjeux/slean-cdn` at runtime, reviving `con-leche`/`nanoda`/`doppio`, or raising build thread caps before measuring full-manifest `slean` RSS (handled in [slean-cache-and-concurrency](/quest/m0/proof-speed/slean-cache-and-concurrency.md)).

## Plan

Decided 2026-12-28 (maintainer, `/quest-plan`):
- ✅ Hybrid everywhere (local + CI): `slean` elaborates/builds proof-only repo modules with `SLEAN_PACK=0`, while stock Lean 4.36.0 builds upstream deps and checker executables and runs `admin/kernel-replay.lean`, `admin/olean-audit.lean`, `admin/check-bv-lrat` (`cake_lpr`), and `replay_fixtures()` (rejected: running `slean` for kernel-replay on `--changed` / dev; local opt-in only while leaving CI on stock Lean).
- ✅ Pin `vjeux/slean` release tarballs by SHA-256 in `flake.nix` (`.#prove`) with `SLEAN_CDN=0` and a dedicated `slean` `LAKE_CACHE_DIR` (rejected: managing `slean` through `elan` and `vjeux/slean-cdn`).

Baseline spike measured 2026-12-28 on `azure-arm` (`origin/main` `2f8d6decb`, `v4.36.0-slean.1.27.0` vs stock `v4.36.0`):
- 20 heavy hand-written `Rind` targets (`LEAN_NUM_THREADS=4`, `--no-cache`): `37.0s` wall / `144.2s` CPU vs `149.6s` wall / `458.6s` CPU (**4.05× wall, 3.18× CPU**).
- Same 20 targets (`LEAN_NUM_THREADS=16`, `--no-cache`): `34.6s` wall / `197.3s` CPU / `9.2 GiB` tree RSS vs `114.4s` wall / `492.0s` CPU / `17.6 GiB` tree RSS (**3.31× wall, 2.49× CPU, 1.9× lower total RAM**).
- `Vg*` + `BvWitnessTest` (`LEAN_NUM_THREADS=4`): `33.8s` wall / `66.6s` CPU vs `146.1s` wall / `246.7s` CPU (**4.32× wall, 3.71× CPU**; `Rind.VgAes` `131s → 25s`).
- TCB cross-check: `slean` (`SLEAN_PACK=0`) emitted standard `.olean`/`.olean.private`/`.olean.server`/`.ilean` files that passed stock Lean 4.36.0's `admin/kernel-replay.lean`, `admin/olean-audit.lean`, and `admin/check-bv-lrat` (`cake_lpr`) with exit 0.

Implementation steps:
1. **Verify cold dependency reuse and dual-directory checker-closure cost before wiring:**
   - Measure a cold `lake.lean_deps()` + `slean` build of `Rind` with `SLEAN_PACK=0 SLEAN_CDN=0` against stock-restored `Mathlib`, `Aeneas`, and `Kraken` `.olean`s, and measure the cost of building the ~210-module transitive import closure of all `lake.lean(["--run", ...])` checker drivers (`DropCheck.lean`, `Sha1HwCheck.lean`, `Sha1NohwCheck.lean`, `Foundations/Isa/X86_64.lean`) separately with stock Lean (cold and warm via stock `/scratch/lake-cache`).
   - Because `slean`'s Lake trace hashes differ from stock Lake's, confirm that `slean` writes only into an isolated `slean` build directory (never overwriting stock `proofs/.lake/build`, `proofs/verified-garbage/.lake/build`, or stock `Mathlib`/`Aeneas`/`Kraken` `.olean`s) and never rebuilds `Mathlib` from source under `SLEAN_CDN=0`. If `slean`'s Lake refuses stock upstream traces and forces a Mathlib rebuild, fix the invocation (e.g. read-only stock deps on `LEAN_PATH`) or stop rather than regressing cold CI.
2. **Package `slean` in `flake.nix` (`.#prove` only):**
   - Fetch `slean-4.36.0-slean.<ver>-{linux,linux_aarch64,darwin,darwin_aarch64}.tar.zst` by pinned SHA-256 from `vjeux/slean`'s `SHA256SUMS` (verify dynamic linking on NixOS with `autoPatchelfHook` or `nix-ld`; keep `elan` intact for stock Lean 4.36.0).
   - Expose `slean`'s bin directory only in `.#prove` via an explicit env var (`RIND_SLEAN_BIN`, not shadowing stock `lean`/`lake` on `PATH` so `.#hol-light`, `.#vg`, replay/audit scripts, and external tools keep stock Lean untouched).
   - Run `slean`'s one-time library expansion (`lean --stdin < /dev/null`) during the Nix build so the store path is read-only-safe for every user and CI runner.
3. **Route only proof-library builds in `proofs/` through `slean` (`SLEAN_PACK=0`, `SLEAN_CDN=0`) in an isolated build dir:**
   - Split `admin/prove_lib/lake.py` / `admin/lean_cache.py` cleanly into two non-overlapping build helpers:
     - **Proof-library builds (`slean`):** builds `Rind` and `RindGenerated` proof modules with `$RIND_SLEAN_BIN/lake`, `SLEAN_PACK=0`, `SLEAN_CDN=0`, a dedicated `LAKE_CACHE_DIR` (`<base>/vjeux--slean---v4.36.0-slean.<ver>`), and an isolated `slean` build output dir that never writes into stock `.lake/build` or `proofs/verified-garbage/.lake/build`.
     - **Stock Lean 4.36.0 builds (untouched by `slean`):**
       - `lake.lean_deps()` (`Mathlib`, `Aeneas`) and `Kraken` (every non-repository dependency outside `lake.repo_closure`),
       - `admin/prove_lib/isa.py` (including `isa.drop_code()`, calling the stock build helper directly rather than the `slean` one), `admin/prove_lib/vg.py`, `admin/prove_lib/spec.py`, and `admin/prove_lib/replay.py`'s `arm_pilot` (every linked executable and standalone workspace in `proofs/verified-garbage/` and `proofs/spec/`),
       - the transitive import closure of **every `lake.lean(["--run", ...])` checker driver** (`DropCheck.lean`, `Sha1HwCheck.lean`, `Sha1NohwCheck.lean`, `Foundations/Isa/X86_64.lean` in `kraken_bytes()`, etc.), built into stock's own `.lake/build` directory so no checker ever interprets `slean`-compiled code and stock/slean never invalidate each other's traces, and
       - `admin/kernel-replay.lean`, `admin/olean-audit.lean`, `admin/check-bv-lrat`, `admin/test-hol-axioms*.lean`, and `replay_fixtures()` (`slean` rejects `KernelReplayFixture.lean`'s `addDeclWithoutChecking` at compile time, so stock Lean must compile fixtures to preserve the negative replay test).
   - Construct `LEAN_PATH` for stock `admin/kernel-replay.lean`, `admin/olean-audit.lean`, and `admin/check-bv-lrat` so proof modules load from `slean`'s build dir (every one covered by `lake.repo_closure` and replayed) while upstream packages (`Mathlib`, `Aeneas`, `Kraken`) and stock-owned checker workspaces always load from stock build dirs.
   - Add cache cleanup/pruning for stale `vjeux--slean---*` directories (so bumping `slean` or running before [slean-cache-and-concurrency](/quest/m0/proof-speed/slean-cache-and-concurrency.md) does not leak unbounded Mathlib-sized cache dirs on shared hosts), and update `proofs/README.md`'s cache cleanup instructions accordingly.
4. **Full-manifest validation, negative tests, and measurements:**
   - Run full `admin/prove lean` on `azure-x64` (and `aarch64` checks on `azure-arm`), exercising `RindGenerated` (`MlDsaRoutines`, `MlKemDecapKey`), `Kraken` (`kraken_bytes`), `drop_code`, `Sha1*Check`, and `verified-garbage` proof imports.
   - Add negative tests verifying that (a) stock `admin/kernel-replay.lean` does not load `slean`-built upstream dependencies (`Mathlib`/`Aeneas`/`Kraken`) unchecked, (b) `lean --run` checker drivers (`DropCheck.lean`, `Sha1*Check.lean`, `Foundations/Isa/X86_64.lean`) resolve imports strictly from stock's build dir, and (c) `replay_fixtures()`, `olean_audit_fixtures()`, and `test-lean-cache` still reject bad evidence on stock Lean.
   - Record before/after cold & warm wall time (including the stock checker-closure cost), total CPU, and aggregate peak RSS in the PR body (needed to size concurrency in [slean-cache-and-concurrency](/quest/m0/proof-speed/slean-cache-and-concurrency.md)), and update `CONTRIBUTING.md`, `UPSTREAM.md`, and `proofs/docs/trust-base.md` to document `slean`'s proof-only, outside-TCB role.

## Hosts

- x86_64 - full `admin/prove lean`, `Kraken`, and `azure-x64` CI parity run on Linux x86_64
- aarch64 - verify `slean` `linux_aarch64` proof build and stock `kernel-replay` on `azure-arm`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof-speed epic
- [Sync slean Lake cache through artifacts.kixel.quest and raise slean build concurrency](/quest/m0/proof-speed/slean-cache-and-concurrency.md) - follow-up cache sync and thread-budget tuning using this PR's measurements
- [Tighten Lean host-slot admission and memory caps](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - calibrates stock Lean's replay/build memory sizing and slot admission
