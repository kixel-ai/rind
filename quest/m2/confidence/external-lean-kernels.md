# [M] Independent external Lean kernels re-check every proof

## Goal

`admin/prove lean` exports each non-overlapping target group of `proofs/` with `leanexport` and re-checks the NDJSON stream through both `nanoda_bin` (independent Rust kernel) and `con-ron` (Rust kernel verified via Aeneas), both already bundled in `leanprover/lean4:v4.36.0`, beside `admin/kernel-replay.lean`. The check fails when either kernel rejects a declaration or encounters an unpinned non-standard axiom, backed by a negative test showing both reject `proofs/KernelReplayFixture.lean`. Out of scope: checking `Mathlib` or `Aeneas` upstream CI independently, or replacing `admin/kernel-replay.lean`.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ run `nanoda_bin` and `con-ron` on each target group's `leanexport` beside `admin/kernel-replay.lean`, placed in `quest/m2/confidence/` so it lands ahead of `m4/verified` (rejected: running all four bundled external checkers in a separate `prove.yml` job; running `nanoda_bin` alone; placing in `m4/verified`). Why: `admin/kernel-replay.lean` replays `.olean` files through Lean's own C++ kernel (`Kernel.Environment.replay`), leaving that C++ kernel as a single point of failure; `leanprover/lean4:v4.36.0` (which `proofs/lean-toolchain` already pins) already ships `leanexport`, `nanoda_bin`, and `con-ron`, adding zero toolchain dependencies.

- **Per-target export:** `lake check --paranoid` assumes a single flat environment and rejects custom axioms, whereas `proofs/` has per-target namespaces that share global names (as `admin/kernel-replay.lean` groups them) and pinned custom axioms for established upstreams (`s2n-bignum`, `Vale`, `aws-lc`, `bv_decide`). Reuse `admin/kernel-replay.lean`'s module-grouping logic (or share the target-group enumeration in `admin/prove`) to run `leanexport` once per target group and pipe or pass each `.ndjson` export to `nanoda_bin` and `con-ron`.
- **Axiom handling:** Verify how `nanoda_bin` and `con-ron` (including `con-ron --pins`) handle custom axioms and `Lean.ofReduceBool` (`bv_decide`), and ensure neither skips checking axiom types or proofs that depend on them. Every custom axiom in the export must remain pinned in `Rind/<Arch>/Axioms.lean` and `admin/ledger`.
- **Negative test:** Extend `kernel_replay` in `admin/prove` so `proofs/KernelReplayFixture.lean` is exported and verified to fail under both `nanoda_bin` and `con-ron` (not only `admin/kernel-replay.lean`).
- **Performance and memory:** Measure wall time and peak RSS on `ubuntu-24.04` (keeping `con-ron --jobs` bounded to fit beside `RIND_PROVE_BUILD_THREADS`), and verify the `lean` job stays comfortably inside its 90-minute timeout in `.github/workflows/prove.yml`.
- **Docs:** Update `proofs/README.md`'s TCB & Axiom Ledger row for kernel checking to name `nanoda_bin` and `con-ron` alongside `admin/kernel-replay.lean`.

## Related

- [Correctness announcement](/quest/m4/correctness-announcement.md) - waits on this quest
- [Vendor and check VG proofs](/quest/m4/verified/vg-proofs/vendor-and-check.md) - relies on this check to replay VG's vendored proofs through independent kernels
