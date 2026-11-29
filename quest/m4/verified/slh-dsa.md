# [L] SLH-DSA (FIPS 205) is proven

## Goal

SLH-DSA key generation, signing, and verification (SHA2 and SHAKE parameter sets) earn `benchmarks/verified.toml`'s strict `✓` on x86_64 and aarch64 against FIPS 205.

## Plan

- `rind/src/mid/slhdsa.rs` is pure Rust built directly over rind's already-proven SHA-256, SHA-512, and Keccak-f (1-way, 4-way, and 8-way AVX-512) primitives.
- Write a FIPS 205 Lean specification (ADRS, WOTS+, XMSS, hypertree, FORS, `slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal`) and cross-check it against ACVP vectors.
- Prove the multi-way hash routines that `mid/slhdsa.rs` calls beyond already-proven `Keccak8Avx512.lean` and s2n-bignum's 4-way Keccak-f:
  - `rind/src/low/x86_64/sha256x8.rs` (8-way AVX2 SHA-256) and `rind/src/low/aarch64/sha256x8.rs` (4-way NEON SHA-256) are Rust `core::arch` intrinsics, not assembly; prove both through Aeneas to Lean over the AVX2/NEON intrinsic models (`Rind.X86_64.Simd` / `Rind.Aarch64.Neon`, as `Keccak8Avx512.lean` does), leaving constant time to `ctgrind`/BINSEC;
  - if `/quest/m4/pq/slh-dsa-shake-x86.md` switches to XKCP's assembly 4-way AVX2 Keccak-f, prove that assembly routine in Lean on VG's x86_64 ISA model with a leakage contract.
- Translate `mid/slhdsa.rs` through Aeneas to Lean, prove each FIPS 205 building block and the top-level keygen, sign, and verify APIs, pin in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, document all parameter sets in `proofs/README.md`, and add `benchmarks/verified.toml` entries for the existing `admin/bench-report` SLH-DSA `OPERATIONS` rows (`sha2-128s`, `sha2-128f`, and `shake-128f`; register additional parameter-set rows first if badging them).

## Related

- [SLH-DSA SHAKE sets run eight-way AVX-512 Keccak-f](/quest/m2/speed/slh-dsa-shake-avx512.md) - wires the already-proven 8-way AVX-512 Keccak-f into `mid/slhdsa.rs`
- [SLH-DSA SHAKE on x86_64 uses XKCP's four-way AVX2 Keccak-f](/quest/m4/pq/slh-dsa-shake-x86.md) - covers 4-way AVX2 Keccak-f for non-AVX-512 x86_64 CPUs
