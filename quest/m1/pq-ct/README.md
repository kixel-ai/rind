# Every hot-tier post-quantum assembly routine has a Lean constant-time proof

## Goal

Every hot-tier post-quantum assembly routine rind runs on x86_64 and aarch64 has a machine-checked constant-time proof (s2n-bignum's `_SAFE` where already applicable without an unmet disjointness premise, checked vendored VG `ConstantTime` via [vg-proofs](/quest/m1/vg-proofs/README.md), or rind's own Lean `VG.ConstantTime` proofs on `RindIsa`), paired with BINSEC coverage of the Rust wrappers around them.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ prove `VG.ConstantTime` in Lean on `RindIsa` for all uncovered PQ assembly routines (12 x86_64 s2n-bignum ML-KEM/Keccak routines, x86_64 s2n-bignum ML-DSA routines plus aliasing-safe `mldsa_pointwise*` on both architectures, and x86_64/aarch64 `mlkem-native` ciphertext compression), paired with BINSEC on the Rust wrappers (rejected: writing new HOL Light `_SAFE` proofs in `thirdparty/s2n-bignum`, which adds HOL Light debt to port; covering only ML-KEM/ML-DSA and leaving compression and Keccak to BINSEC/ctgrind).

- Each child models its routines in `proofs/verified-garbage/RindIsa/`, binds them to the exact bytes rind's release build emits via `admin/prove lean`, cosimulates every newly used instruction via `admin/prove vg`, proves `VG.ConstantTime` with zero new axioms, pins the theorems in `Rind/<Arch>/Axioms.lean`, and updates `TESTING.md` and `ALGORITHMS.md`.
- Once all children and [vg-proofs/bridge-from-checked](/quest/m1/vg-proofs/bridge-from-checked.md) land, update `AUDIT.md` and `TESTING.md` to record full assembly constant-time proof coverage across ML-KEM, ML-DSA, X-Wing, and SHA-3 on hot x86_64 and aarch64 tiers.

## Related

- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m1/vg-proofs/README.md) - converts VG's ML-KEM-768 `VgMlKem768Ct.lean` leakage axioms into zero-axiom checked theorems
- [x86_64 ISA models are hardened via edge-case cosimulation and HOL Light cross-checking](/quest/m2/tcb/x86-isa-hardening.md) - hardens the `RindIsa/X86_64` semantics these proofs rest on
