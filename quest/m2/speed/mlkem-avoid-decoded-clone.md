# [M] Avoid duplicate decoded ML-KEM allocations on keygen and EncapKey::clone

## Goal

Eliminate the duplicate `Box<Decoded>` allocation during ML-KEM key generation (`DecapsulationKey::from_parts` / `encapsulation_key()`) and `EncapKey::clone` for ML-KEM-512, 768, and 1024 without regressing encapsulation or decapsulation, breaking `rind/tests/zeroing.rs` heap wiping, or breaking Aeneas Lean proofs (leaving ML-KEM-768's `DecapKey` lazy-decode work to `mlkem768-keygen-lazy-decode.md`).

## Plan

Decided 2026-12-07 (maintainer, `/quest-import`): ✅ fix the duplicate `Box<Decoded>` allocation on 512/1024 keygen and `EncapKey::clone` (rejected: closing because rind already beats `aws-lc-rs`).

- `DecapsulationKey::from_parts` (`rind/src/high/kem.rs:240-251`) stores both `key: A::DecapKey` and `public: EncapsulationKey<A>` via `DecapKey::encapsulation_key()` (`rind/src/mid/mlkem.rs:332-343`). When `vg_encaps::<P>()` is `None` (all ML-KEM-512, all ML-KEM-1024, and ML-KEM-768 on non-VG targets), keygen allocates `Box<Decoded>` once (3 to 10 KiB) and immediately clones it a second time in `EncapKey::clone` (`mlkem.rs:955`), allocating 20,480 B on ML-KEM-1024 (where `swole bench` on Zen 5 shows `L1d MPKI = 12.37` vs `aws-lc-rs`'s `1.56`, and Apple silicon keygen is only 2 to 5% ahead of `aws-lc-rs`).
- Do not blindly drop `decoded` to `None` on non-VG paths without a caching strategy: when `self.decoded` is `None` and `vg_encaps::<P>()` is `None`, `encaps_mitigated` (`rind/src/mid/mlkem.rs:1054-1055`) re-runs `Decoded::new(&self.bytes)` and `Self::new(...)` on every `encapsulate()` call, which would severely regress callers that reuse a generated or cloned `EncapsulationKey` (including HPKE). Note that `rind-bench/benches/mlkem.rs`'s existing `encaps` and `combined` rows reparse `EncapsulationKey::new(bytes)` each iteration and therefore cannot detect that regression.
- Evaluate ownership options that avoid both the duplicate keygen allocation and repeated re-decoding on reuse (such as lazy one-time decode on `EncapKey`, sharing `Decoded` across clones/key pairs with zeroing on final drop, or eliminating the redundant `EncapsulationKey` copy inside `DecapsulationKey::from_parts`), subject to `size_of::<EncapsulationKey<A>>() < 8192`, `size_of::<DecapsulationKey<A>>() < 8192`, whole-value and freed-heap zeroing (`rind/tests/zeroing.rs:367-405`), and Aeneas translatability (`admin/prove lean`).
- Measure `keygen`, `encaps`, `decaps`, `combined`, `EncapKey::clone`, and repeated `encapsulate()` on a generated and cloned `EncapsulationKey` (without reparsing bytes) for ML-KEM-512, 768, and 1024 across dispatched and portable paths, keeping known-answer vectors and Lean proofs green.

## Related

- [ML-KEM-768 keygen closes the non-AVX-512 and Apple M4 gap without regressing decaps](/quest/m2/speed/mlkem768-keygen-lazy-decode.md) - owns ML-KEM-768's own `DecapKey` decoded cache
- [ML-KEM-768 earns the ✓ from pyca/verified-garbage's proof](/quest/m4/verified/mlkem-vg.md) - translates `rind/src/mid/mlkem.rs` with Aeneas

## Closes

- [#1667](https://github.com/kixel-ai/rind/issues/1667)
