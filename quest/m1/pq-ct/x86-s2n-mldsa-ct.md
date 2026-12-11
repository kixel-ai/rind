# [L] x86_64 and aarch64 ML-DSA assembly routines have aliasing-safe Lean ConstantTime proofs

## Goal

Every hot-tier s2n-bignum ML-DSA assembly routine without an applicable constant-time theorem has a zero-axiom `VG.ConstantTime` proof in Lean over `RindIsa`: x86_64 `mldsa_ntt`, `mldsa_intt`, and `mldsa_reduce` (which lack upstream `_SAFE` theorems), plus aliasing-safe `ConstantTime` proofs (dropping upstream's disjoint-input hypothesis, which Rust shared borrows do not guarantee, per `UPSTREAM.md`) for x86_64 `mldsa_pointwise` and both x86_64 and aarch64 `mldsa_pointwise_acc_l4`, `mldsa_pointwise_acc_l5`, and `mldsa_pointwise_acc_l7`, byte-checked against rind's release builds and paired with `ct_binsec_mldsa_*` on the Rust wrappers.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ prove `VG.ConstantTime` in Lean on `RindIsa` for all uncovered ML-DSA assembly routines, closing both the missing x86_64 `_SAFE` theorems (`mldsa_ntt`, `mldsa_intt`, `mldsa_reduce`) and the shared-borrow aliasing gap noted in `ALGORITHMS.md:323-328` and `UPSTREAM.md` (`mldsa_pointwise`, `mldsa_pointwise_acc_l{4,5,7}`).

- Model the 7 x86_64 routines and 3 aarch64 routines in `proofs/verified-garbage/RindIsa/{X86_64,AArch64}/`, extending and cosimulating (`admin/prove vg`) any missing AVX2 or NEON instructions and verifying exact byte equality against rind's release builds in `admin/prove lean`.
- Prove `VG.ConstantTime` over preconditions matching safe Rust calls (the two read-only inputs may overlap; only the `&mut` output is disjoint from the inputs and code/stack).
- Confirm `test::binsec::ct_binsec_mldsa_{44,65,87}` covers the Rust wrappers on both x86_64 and aarch64.
- Pin every theorem in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean` (zero custom axioms) and update `TESTING.md`, `ALGORITHMS.md`, and `proofs/README.md`.
