# [XL] Vendor and kernel-check VG's Lean proof closure in proofs/verified-garbage

## Goal

Every `pyca/verified-garbage` (VG) routine in `admin/import-vg`'s `ROOTS` has its transitive Lean proof closure copied into `proofs/verified-garbage/` in git, built inside `proofs/`'s Lake workspace, checked by `admin/ledger` (zero `sorry`, `admit`, `native_decide`, or custom axioms), and replayed by `admin/prove lean` through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`. `admin/import-vg-models --check` (or a sibling proof importer) checks the vendored proof closure against VG's pinned revision (listing any minimal local Lean 4.36 compatibility patches in `proofs/verified-garbage/RIND.md`), and `prove.yml` builds and checks it reliably within hosted runner memory and time limits using Lake's artifact cache and input-keyed caching.

## Plan

Decided 2026-12-04 (maintainer, `/quest-plan`): ✅ vendor VG's transitive Lean proof closure into `proofs/verified-garbage/` in git and build it in `proofs/`'s Lake workspace (rejected: fetching and checking VG's proofs from a pinned checkout in CI without vendoring the proof source). Treat VG as a reference to copy from rather than a trusted upstream.

- **Lean toolchain alignment:** At `admin/import-vg`'s current pin (`7768cb5e`), VG targets Lean `v4.35.0` while `proofs/lean-toolchain` pins `v4.36.0` (and VG's `main` is already on `v4.36.0`). Either re-pin `admin/import-vg` to a `v4.36.0` VG commit (updating `admin/import-vg`, `admin/import-vg-models`, and `admin/vg-binding` together) or record any minimal `v4.36.0` compatibility edits in `proofs/verified-garbage/RIND.md`, following `CONTRIBUTING.md#upstream`.
- **Closure scoping:** Copy only the transitive import closure of the `Verified` / `VerifiedScrubbed` artifact registrations for the VG routines rind actually calls (`admin/import-vg`'s `ROOTS`), leaving out VG's unused architectures, unused algorithms, and test-only files (which declare intentional test axioms). Check license headers (`Apache-2.0 OR BSD-3-Clause`, taken under `Apache-2.0`) and `admin/scan-license`.
- **No hidden axioms or `sorry`:** Include the vendored VG proof modules in `admin/ledger` (failing on any `sorry`, `admit`, `sorryAx`, `native_decide`, or `axiom` declaration inside `proofs/verified-garbage/VerifiedGarbage/`) and pin `#print axioms` on every imported VG `Verified` artifact theorem (allowing only Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`, plus any audited `bv_decide` LRAT axioms if VG uses them).
- **Kernel replay and CI budget:** Ensure `admin/prove lean` replays the vendored VG proof modules through `admin/kernel-replay.lean`, `nanoda_bin`, and `con-ron`. Measure build time, peak RSS, and artifact-cache size on `ubuntu-24.04`; if building VG's proof closure pushes `prove.yml`'s `lean` job past its 90-minute or RAM budget, split VG's proof build/replay into its own input-keyed `vg-proofs` job in `prove.yml` (keyed on `proofs/verified-garbage/` and `proofs/lean-toolchain` so it rebuilds only when VG's vendored proofs or Lean move, and runs uncached nightly) whose built `.olean` artifacts `lean` consumes.
- **Keep cosimulation and byte checks:** Keep `admin/prove vg` (`admin/vg-bytes` and hardware/SDE/QEMU instruction cosimulation) unchanged: checking VG's Lean proofs removes trust in VG's CI and proofs, while `admin/prove vg` continues to check VG's ISA models and emitted bytes against real CPUs.

## Required

- [Independent external Lean kernels re-check every proof](/quest/m2/confidence/external-lean-kernels.md) - replays VG's vendored proofs through `nanoda_bin` and `con-ron` alongside Lean's C++ kernel
- [admin/vg-binding and vg-print verify Prog terms, citations, and direct VG roots](/quest/m2/verified-garbage/binding-soundness.md) - ensures every VG root and registration mapping is sound before vendoring their proof closures

## Related

- [Bridge VG axioms directly from checked vendored theorems](/quest/m4/verified/vg-proofs/bridge-from-checked.md) - consumes the vendored checked VG artifacts to retire hand-restated VG axioms
