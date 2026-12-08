# [M] Binary ELF Drop::drop zeroization proofs cover every secret key type

## Goal

Every secret key type checked dynamically by `rind/tests/zeroing.rs` (including heap-owned secret buffers wiped before deallocation where statically reachable from `Drop::drop`) has its release ELF `Drop::drop` bytes lifted into `RindIsa` and proven to zero every byte in `[self .. self + size_of::<T>()]` on x86_64 and aarch64, with an automated check ensuring no new secret key type in `rind/tests/zeroing.rs` is omitted from `admin/prove`.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ expand the calibrated automated ELF `Drop::drop` zeroization checker to every secret key type in `rind/tests/zeroing.rs` as a follow-up once the four-type calibration validates LLVM patterns and CI cost (rejected: bundling every key type into the initial calibration quest; dropping).

- **Enumerate every key type from `rind/tests/zeroing.rs`:** Drive the target list from one shared manifest or check `rind/tests/zeroing.rs` against the `admin/prove` drop-proof manifest so adding a new secret key type to `zeroing.rs` fails CI unless its binary zeroization proof is also registered.
- **Handle remaining LLVM patterns:** Extend the ELF-to-`RindIsa` lifter for any additional `Drop::drop` shapes emitted across RSA, ECDSA, P-256/P-384/P-521, ML-DSA, SLH-DSA, HPKE, OPRF, VRF, FROST, SPAKE2+, OPAQUE, and HMAC/HKDF keys (such as enum tag switches, nested `Box` wipes before `dealloc`, and unrolled vector zeroing loops), cosimulating any added instructions in `admin/prove vg`.
- **Update TCB ledger:** Update `proofs/README.md` to note that `Drop::drop` zeroization of every secret key type is machine-checked on release ELF binaries on x86_64 and aarch64 rather than trusted to dynamic tests alone. Leave `rind-fips` service-epilogue stack wiping as a follow-up once `m5/fips` unparks.

## Required

- [Automated ELF Drop::drop zeroization proofs calibrated on four core key types](/quest/m4/verified/elf-lifting/drop-zeroing-calibration.md) - provides the automated ELF-to-`RindIsa` lifter and symbolic zeroization tactic
