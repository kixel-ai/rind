# [M] Remaining pyca/verified-garbage wrappers gain BINSEC regions

## Goal

rind's Rust around every `pyca/verified-garbage` (VG) routine it calls is checked by a `ct_binsec_*` region, the routine stubbed by its Lean leakage contract where BINSEC cannot decode it, and each `ct_qemu_*` harness drops the VG cases those regions cover. Lean states every contract on both targets (`proofs/Rind/<Arch>/Vg*Ct.lean`).

Regions already cover:

- on x86_64, every AVX-512 and VAES routine, stubbed, and, run natively on a CPU with AVX2 and ADX, AVX2 ChaCha20 (`ct_binsec_chacha20`), the ADX P-256 public key (`ct_binsec_p256_ifma`) and ECDH (`ct_binsec_ecdh_p256`), the ADX P-384 `d·G` (`ct_binsec_ecdh_p384`), and the RSA precompute (`ct_binsec_rsa2048_sign`);
- on aarch64, SVE2 ChaCha20-Poly1305 (`ct_binsec_chacha20_poly1305_vg`) and ML-KEM-768 encapsulation (`ct_binsec_mlkem768_vg_aarch64`).

## Hosts

- linux - `admin/ct-binsec` runs aarch64 regions natively under gdb on aarch64 Linux (and x86_64 regions on x86_64 Linux); not in a VM on Apple M4, whose SME without SVE gdb 17.2 cannot read registers on

## Plan

Decided 2026-12-10 (maintainer, `/quest-plan`) to use the checked leakage proofs directly and keep BINSEC wrapper checks and harness retirement outside the correctness announcement. [The assembly bridge](https://github.com/kixel-ai/rind/pull/2011) supplies those proofs independently of the functional wrapper generator.

Follows the choices settled with the maintainer on 2026-11-21:

- On x86_64, add regions for the wrappers that have none, with no stub if BINSEC decodes the routine:
  - ADX ECDSA verification, P-256 (`vg_ecdsa_p256_verify_adx`) and P-384 (`vg_ecdsa_p384_verify_adx`), whose inputs are all public;
  - ML-KEM-768 encapsulation, with `H(ek)` given or not, at the baseline, AVX, and AVX2 widths, which takes a secret message, and both encapsulation key checks, whose input is public;
  - P-384's `d·G` without ADX (`vg_ec_p384_public_key`), which takes a secret scalar.
- On aarch64, add each remaining routine to `admin/ct-binsec`'s `CONTRACTS`, checking that every leakage projection in its contract is public in rind's call, and force the CPU check that picks it, as x86_64's `force_vg_contracts` does:
  - AES-GCM's powers setup, seal, and open (`low::aarch64::aes_gcm_vg`, `VgAesGcmCt.lean`), retiring `ct_qemu_aes_gcm_vg`;
  - NEON ChaCha20-Poly1305 seal and open (`VgChaCha20Poly1305Ct.lean`), retiring `ct_qemu_chacha20poly1305`'s VG cases;
  - ChaCha20 on SVE2 (`VgChaCha20Ct.lean`), retiring `ct_qemu_chacha20`'s VG cases;
  - PBKDF2's four routines (`VgPbkdf2Ct.lean`), retiring `ct_qemu_pbkdf2`'s VG cases;
  - ML-KEM-768's encapsulation key check (`vg_mlkem768_check_ek`, `VgMlKem768Ct.lean`), whose input is public, with no stub if BINSEC decodes it: `ct_binsec_mlkem768_vg_aarch64` runs only encapsulation, and the other regions deny the SHA-3 instructions that select VG's check;
  - the SHA-512 compression (`VgSha512Ct.lean`), which `ct_qemu_hmac` reaches through HMAC-SHA384 and HMAC-SHA512.
- BINSEC may decode the NEON ChaCha20 and the P-256, P-384, and RSA precompute routines (`VgP256Ct.lean`, `VgP384Ct.lean`, `VgRsaCt.lean`), which need no stub if so: check that a region runs each that takes a secret.
- Apply the per-case retirement rule: retire only the covered VG cases from each `ct_qemu_*` harness in the PR that lands its wrapper's BINSEC region, never before, and preserve any non-VG coverage in shared harnesses. Update `TESTING.md`'s constant-time column to cite the theorem and region.
- Retire a `ct_binsec_…` region only when it covers VG code alone.
- When `admin/import-vg`'s pin moves, recheck that each landed contract's declared leakage is still public in rind's call (ML-KEM-768's `leakRho` is `ρ`, in the encapsulation key; P-256 ECDH's `leak` is the peer's public key bytes; AES-GCM's count of powers is fixed by its setup; ChaCha20-Poly1305 open's `openLeak` is whether it returns 1, which rind returns); `CONTRACTS` and its gdb stubs rely on it.
- `ct_binsec_*` regions on aarch64 require an aarch64 Linux host (`ubuntu-24.04-arm` or equivalent) to run natively under gdb.
