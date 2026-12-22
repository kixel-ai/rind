# [M] Restore empirical SDE/QEMU constant-time traces for ungrounded VG assembly

## Goal

Restore the 23 Intel SDE and QEMU constant-time trace harnesses retired in [kixel-ai/rind#2440](https://github.com/kixel-ai/rind/pull/2440) for every assembly routine whose Lean leakage proof still rests on an unaudited VG/RindIsa ISA model or unaudited leakage observer, so empirical hardware/emulator constant-time checking remains active until both the ISA semantics and leakage observer earn audited foundations.

Non-goals: re-adding `dudect` or restoring harnesses for routines whose ISA and leakage observer are already grounded on audited foundations.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit, amending the 2026-11-18 retirement rule in [verified](/quest/m2/verified/README.md)): ✅ keep empirical SDE/QEMU constant-time traces until a routine's ISA refinement and leakage observer both rest on audited foundations, and restore the 23 traces retired in [kixel-ai/rind#2440](https://github.com/kixel-ai/rind/pull/2440) on unaudited VG models (rejected: retiring SDE/QEMU harnesses once an unaudited VG leakage proof exists).

- Inspect [kixel-ai/rind#2440](https://github.com/kixel-ai/rind/pull/2440) to list all 23 retired `ct_sde_*` and `ct_qemu_*` harnesses and cross-check each routine's foundation status against `admin/lean_foundations.py` (including `X86_OBSERVER` and `UNAUDITED_TREES`).
- Restore every harness whose underlying assembly routine still relies on an unaudited ISA model (`proofs/verified-garbage/`, `RindIsa`) or unaudited leakage observer (`proofs/Foundations/Isa/Observer.lean`) into `admin/ct-sde`, `admin/ct-qemu`, and their CI workflows (`ctgrind.yml`).
- Add a guard (or clear comment + ledger check) so future harness retirements check that the routine's constant-time proof is foundation-`✓` before removing its empirical SDE/QEMU trace.
- Verify the restored harnesses pass under `admin/ct-sde` (Linux x86_64) and `admin/ct-qemu` (Linux aarch64/qemu) and run `just ci`.

## Hosts

- linux - `admin/ct-sde` and `admin/ct-qemu` run on Linux

## Related

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - discharges x86_64 ISA models (observer remains separate)
- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - discharges AArch64 ISA models onto Sail
- [Every rind path is proven, with the smallest trust base](/quest/m2/verified/README.md) - records the amended SDE/QEMU retirement rule
