# [M] Remaining pyca/verified-garbage routines gain Lean leakage contracts and BINSEC wrapper regions

## Goal

Every remaining `pyca/verified-garbage` (VG) assembly routine that rind vendors on x86_64 and aarch64 (aarch64 NEON ChaCha20-Poly1305, x86_64 IFMA ChaCha20-Poly1305, X25519/Ed25519 IFMA, RSA IFMA, P-256/P-384 ADX, and Zen 5 AVX-512 AES-GCM) has its VG `ConstantTime` leakage contract imported into Lean and its Rust wrapper checked by a `ct_binsec_*` region, retiring each dedicated SDE/QEMU trace harness once its wrapper region lands.

## Plan

Follows the settled choices recorded in `/quest/m2/verified-garbage/leakage-contracts.md` (2026-11-21):

- For each remaining vendored VG routine set:
  - vendor its `Impl/` closure and bind its `Prog` to rind's bytes via `admin/vg-bytes --progs`;
  - verify every declared leakage projection in VG's contract is genuinely public in rind's call;
  - state `ConstantTime` of that `Prog` in `proofs/Rind/<Arch>/` and pin it in `Axioms.lean`;
  - add a `ct_binsec_*` wrapper region in `admin/ct-binsec`'s `CONTRACTS` stubbing the VG routine by its contract (forcing the CPU dispatch check as `ct_binsec_mlkem768_vg` does).
- Retire each covered `ct_sde_*` or `ct_qemu_*` harness only in the PR that lands its wrapper's BINSEC region, never before, and update `TESTING.md`'s constant-time column to cite the axiom and region.
- `ct_binsec_*` regions on aarch64 require an aarch64 Linux host (`ubuntu-24.04-arm` or equivalent) to run natively under gdb.

## Required

- [rind imports pyca/verified-garbage's leakage contracts, and retires the harnesses they cover](/quest/m2/verified-garbage/leakage-contracts.md) - establishes the `Prog` binding, `CONTRACTS` stubbing, and harness-retirement pattern on the first three VG routines
