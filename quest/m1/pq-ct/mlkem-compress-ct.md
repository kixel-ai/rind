# [M] mlkem-native AVX2 and NEON ciphertext compression routines have Lean ConstantTime proofs

## Goal

All eight `mlkem-native` ciphertext compression assembly routines rind imports (`poly_compress_d4`, `poly_compress_d5`, `polyvec_compress_d10`, and `polyvec_compress_d11` on x86_64 AVX2 and aarch64 NEON, which currently have HOL Light functional proofs but no constant-time theorems) have zero-axiom `VG.ConstantTime` proofs in Lean over `RindIsa/{X86_64,AArch64}`, byte-checked against rind's release builds and paired with BINSEC coverage of their Rust wrappers.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ prove `VG.ConstantTime` in Lean on `RindIsa` for `mlkem-native`'s ciphertext compression routines alongside the x86_64 ML-KEM and ML-DSA kernels (rejected: leaving compression CT to BINSEC/ctgrind alone).

- Model the 4 x86_64 AVX2 routines and 4 aarch64 NEON routines in `proofs/verified-garbage/RindIsa/{X86_64,AArch64}/`, checking exact emitted bytes (including rind's trailing `vzeroupper` on x86_64) in `admin/prove lean` and cosimulating every modeled instruction in `admin/prove vg`.
- Prove `VG.ConstantTime` showing branches and memory accesses depend only on public pointers and entry/return addresses (every polynomial coefficient is secret).
- Verify `test::binsec::ct_binsec_mlkem{512,768,1024}` reaches the Rust wrappers around each compression routine on both x86_64 and aarch64.
- Pin the 8 theorems in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` (zero custom axioms) and update `TESTING.md`, `ALGORITHMS.md`, and `proofs/README.md`.
