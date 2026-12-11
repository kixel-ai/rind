# [S] aarch64 VG ML-KEM-768 encapsulation variants have checked Lean ConstantTime proofs and BINSEC wrapper coverage

## Goal

Both of `pyca/verified-garbage`'s aarch64 ML-KEM-768 encapsulation variants (which rind dispatches on aarch64 cores with SHA-3 instructions in `rind/src/low/aarch64/mlkem768_vg.rs`) have zero-axiom `VG.ConstantTime` theorems proved directly from the checked vendored VG artifacts (no axioms), paired with a `ct_binsec_*` region in `admin/ct-binsec` checking rind's Rust wrapper with the VG routines stubbed by their contracts, retiring `low::aarch64::mlkem768_vg::ct_qemu_mlkem768_variants` from `admin/ct-qemu`.

## Hosts

- linux - `admin/ct-binsec` runs aarch64 regions natively under gdb on aarch64 Linux (`ubuntu-24.04-arm` or equivalent)

## Plan

Split out of [leakage-contracts-remaining](/quest/m2/tcb/leakage-contracts-remaining.md) into `m1/pq-ct/` during review of this plan so full hot-tier PQ assembly constant-time coverage (including aarch64 VG ML-KEM-768 encapsulation) gates `m1/pq-ct/README.md` without pulling unrelated non-PQ TCB work into `m1`.

- Confirm every declared leakage projection in VG's aarch64 ML-KEM-768 encapsulation contracts is genuinely public in rind's call (mirroring `Rind/X86_64/VgMlKem768Ct.lean`).
- Prove `VG.ConstantTime` for both aarch64 encapsulation `Prog`s directly from the checked vendored VG artifacts in `proofs/verified-garbage/` (zero new axioms), bound to rind's compiled ELF bytes via `vg-print` and `admin/vg-bytes --progs`, and pin them in `proofs/Rind/Aarch64/Axioms.lean`.
- Add a `ct_binsec_mlkem768_vg_aarch64` wrapper region in `admin/ct-binsec`'s `CONTRACTS` stubbing the VG routines by their contracts, retire `ct_qemu_mlkem768_variants`, and update `TESTING.md`.

## Required

- [Bridge VG claims directly from checked vendored theorems](/quest/m1/vg-proofs/bridge-from-checked.md) - provides the checked vendored VG artifacts and `vg-print` / `admin/vg-bytes` binding so these theorems land with zero axioms
