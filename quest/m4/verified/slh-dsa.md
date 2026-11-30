# [L] SLH-DSA (FIPS 205) is proven

## Goal

SLH-DSA key generation, signing, and verification (SHA2 and SHAKE parameter sets) earn `benchmarks/verified.toml`'s strict `✓` on x86_64 and aarch64 against FIPS 205.

## Plan

- `rind/src/mid/slhdsa.rs` is pure Rust built directly over rind's already-proven SHA-256, SHA-512, and Keccak-f (1-way, 4-way, and 8-way AVX-512) primitives.
- The FIPS 205 Lean specification is `proofs/Rind/SlhDsa.lean`, all twelve sets over the SHA-2, SHAKE256, HMAC, and MGF1 specs the other proofs use, run by `admin/spec-tests` on ACVP's keyGen, sigGen, and sigVer vectors and against rind. It hashes 1,000 to 2,000 times a second, so an `s` set's signature takes too long to test; if a proof needs that, a twin over machine words, proven equal, would run it.
- Prove the multi-way hash routines that `mid/slhdsa.rs` calls beyond already-proven `Keccak8Avx512.lean` and s2n-bignum's 4-way Keccak-f:
  - `rind/src/low/x86_64/sha256x8.rs` (8-way AVX2 SHA-256) and `rind/src/low/aarch64/sha256x8.rs` (4-way NEON SHA-256) are Rust `core::arch` intrinsics, not assembly; prove both through Aeneas to Lean over the AVX2/NEON intrinsic models (`Rind.X86_64.Simd` / `Rind.Aarch64.Neon`, as `Keccak8Avx512.lean` does), leaving constant time to `ctgrind`/BINSEC;
  - `rind/src/low/x86_64/sha3_keccak4x_avx2.rs`, XKCP's four-way AVX2 Keccak-f ported to intrinsics, and the eight-way one-block SHAKE256 around `Keccak8Avx512.lean`'s permutation in `rind/src/low/x86_64/sha3_keccak8_f1600.rs`, the same way, following the plan in `ALGORITHMS.md`'s SLH-DSA section.
  - A new intrinsic model is checked only on hardware: x86_64's by `admin/simd-vectors.rs` on an x86_64 Linux CPU with AVX2 (and `admin/avx512-vectors.rs` for AVX-512), so the x86_64 kernels need such a host.
- Translate `mid/slhdsa.rs` through Aeneas to Lean, prove each FIPS 205 building block and the top-level keygen, sign, and verify APIs against `Rind/SlhDsa.lean`, pin in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all parameter sets in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` SLH-DSA `OPERATIONS` rows (`sha2-128s`, `sha2-128f`, and `shake-128f`; register additional parameter-set rows first if badging them).
  - Aeneas cannot instantiate `Params` at a concrete set (its auto-trait supertraits, as `UPSTREAM.md` records for ML-KEM), so start the translation from the generic `verify` and `KeyPair` methods, as ML-KEM's does.
  - A spike in [kixel-ai/rind#1263](https://github.com/kixel-ai/rind/pull/1263) (2026-11-29, Charon and Aeneas nightly-2026.11.03, from the generic `verify` and `KeyPair` methods, with `low`, `mid::sha2`, `mid::sha3`, `mid::rng`, and `mid::util` opaque) translated the address setters, `Hasher::new`, `to_int`, `fors_indices`, and the callers that only call the rest (`verify`, `top_root`, the `KeyPair` methods), but refused the bodies of 14 functions and of the closures in six (`Hasher::f` and `prf_msg` among them, whose own bodies translated), leaving each a `sorry` (or, for `merkle_sign`, nothing), so the proof first needs `mid/slhdsa.rs` reshaped for Aeneas, its speed measured against today's with `bench`, or a hand model of each, quote-checked by `admin/prove`. What it refused:
    - nested borrows, the `&[&[u8]]` the hashing glue passes: `shake256`, `sha2`, and `Hasher::thash_in` (and `shake256_xn` and `Sha256State::finish_x8` below them);
    - closures returning borrows, in `core::array::from_fn` and `each_ref().map` ("Can't end abstraction ... non-endable"): `Hasher::f`, `wots_gen_leaves`, `treehash`, and `thash_in`;
    - loops over borrowed state ("Could not match the contexts"): `sign_internal`, `hash_message`, `wots_gen_leaves`, and `compute_root`, and a shared loan holding borrows in `prf_msg`'s closure;
    - a `continue` to an outer loop: `treehash`;
    - the slice pattern `if let ([input], [addr, ..])` (`&raw const`) and an internal error: `Hasher::thash`;
    - "Unreachable", "Unimplemented", and "There should be no bottoms in the value", from the chunked iteration: `chain_lengths`, `merkle_sign`, `wots_pk_from_sig`, `fors_sign`, and `fors_pk_from_sig`.
