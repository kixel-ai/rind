# [M] Drop con-ron, resolve nanoda on demand, and move nanoda to a weekly Rind-only check

## Goal

Strict `admin/prove lean` and the release gate run fresh Lean `admin/kernel-replay.lean` replay paired with a compiled axiom-allowlist audit (rejecting `sorryAx` and any unpermitted axiom across compiled declarations, independent of external binaries), the `kixel-ai/con-ron` fork (along with its three hash-pinned `VerifiedGarbage` proof patches in `admin/import-vg-models` and `proofs/verified-garbage/RIND.md` and the `Nat.mul` export workaround in `admin/external-kernels`) is retired, `nanoda` is removed from `devShells.prove` (exposed as a flake package resolved on demand via `nix build` and kept in the Linux Nix cache), and `nanoda_bin` runs on a weekly schedule over `Rind` modules only (excluding vendored `VerifiedGarbage`, with `LEAN_NUM_THREADS` propagated cleanly out of `lake_build()`), cutting 81+ minutes of sequential external-kernel wall time from `admin/prove lean` and unblocking releases.

Non-goals: weakening `admin/kernel-replay.lean`, `proofs/KernelReplayFixture.lean`, or compiled axiom-allowlist enforcement, removing `nanoda_bin` from weekly verification, or changing `bv_decide` certificate verification (owned by [bv-decide-lrat-check](/quest/m1/bv-decide-lrat-check.md)).

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`, superseding the 2026-12-12 dual-external-kernel ruling in [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md)): ✅ keep fresh Lean `kernel-replay` plus the compiled axiom-allowlist audit strict on every `admin/prove lean` and release gate, drop the `con-ron` fork (plus its 3 VG proof patches and `Nat.mul` export hack), move `nanoda_bin` out of `devShells.prove` (folding the former `prove-shell-kernel-forks.md` quest here) to a weekly scheduled job checking `Rind` only (rejected: keeping `nanoda_bin` on release gates for `Rind` only; dropping both `nanoda` and `con-ron` completely). Why: running two forked Rust Lean kernels sequentially over 5,608 modules (4,015 of them vendored VG) took 81+ minutes before VG was even added while missing real TCB gaps (`bv_decide` LRAT certificates, compiler overrides, hand-modeled Rust shims, and `Drop`).

- **Retain compiled axiom-allowlist enforcement in strict `admin/prove lean`:**
  - Because fresh `admin/kernel-replay.lean` checks an axiom's type and accepts it as an assumption (and source-level `admin/ledger` cannot see all generated declarations, as `proofs/ExternalKernelFixture.lean:19-22` demonstrates), move the compiled axiom-allowlist check (`admin/external-kernels:531-538,606-608`, rejecting `sorryAx` and any axiom outside Lean's standard three, `bv_decide` shape, and `#print axioms`/`#bv_axioms` pins) into `admin/kernel-replay.lean` (or a fast companion pass run by strict `admin/prove lean` over the replayed environment).
  - Verify with a negative fixture test (matching `proofs/ExternalKernelFixture.lean`) that an unpermitted axiom or `sorryAx` in a compiled declaration fails strict `admin/prove lean` without running external binaries.
- **Retire `con-ron`:**
  - Remove `con-ron` from `flake.nix` (`devShells.prove`, packages, and Nix cache publication), `admin/external-kernels` (including the `Nat.mul` export workaround at `admin/external-kernels:349-353` and `con-ron` fixture checks), `admin/prove`, `UPSTREAM.md`, `proofs/README.md`, `docs/audit/overview.md`, and `TESTING.md`.
  - Remove the three `con-ron` stack-overflow proof patches (`patch_carry`, `patch_crt`, `patch_decode`) from `admin/import-vg-models` and `proofs/verified-garbage/RIND.md` (if still present before [prune-vg-proofs](/quest/m0/proof-speed/prune-vg-proofs.md) lands).
- **Remove `nanoda` from `devShells.prove` and schedule weekly `Rind`-only runs:**
  - Expose `nanoda` as a flake package (removing it and `RIND_NANODA_BIN` from `devShells.prove` while keeping it in the Linux cache publication set so macOS and normal `spec-server`/`spec-tests`/`admin/prove lean` shell setups never build `nanoda`).
  - In `admin/prove`'s `external_kernels`, resolve `nanoda` on demand via `nix build --no-link --print-out-paths` (honoring `RIND_NANODA_BIN` overrides), fix `lake_build()`'s subshell bug so sized `LEAN_NUM_THREADS` / `RIND_PROVE_BUILD_THREADS` propagate into `admin/external-kernels` instead of falling back to `"4"`, and scope weekly `admin/prove external-kernels` to `Rind` roots only (excluding `VerifiedGarbage`).
  - Change strict `admin/prove lean` so it completes after Lake build + `admin/kernel-replay.lean` + compiled axiom-allowlist audit + `.olean`/ledger/quote/binding checks and writes its strict `lean-<hash>` verdict without invoking `admin/external-kernels`.
  - Add a weekly scheduled job in `.github/workflows/prove.yml` (non-release-blocking, alerts on failure) running `nanoda_bin` over `Rind`, with `proofs/ExternalKernelFixture.lean` still testing `nanoda_bin` rejection of unchecked theorems and unpermitted axioms.
- **Validation:** confirm `admin/external-kernels --fixtures` passes under `nanoda_bin`, strict `admin/prove lean` rejects an unpermitted compiled axiom / `sorryAx` and completes without `con-ron` or `nanoda_bin` on the critical path, `nix develop .#prove` on macOS / unpublished Linux pins builds no `nanoda`, `just ci` passes, and record before/after strict wall time.

## Related

- [Check the Lean proofs on a self-hosted runner](/quest/m0/nightly-green/prove-lean-time-limit.md) - brings strict `lean` back into `prove.yml` and unblocks releases
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - eliminates the 4,015-module VG mirror from everyday Lean runs
- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - speeds up incremental strict replay
- [Verify bv_decide LRAT certificates with a verified checker](/quest/m1/bv-decide-lrat-check.md) - closes the 1,753-axiom `bv_decide` TCB gap
