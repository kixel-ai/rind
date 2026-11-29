# [L] SLH-DSA (FIPS 205) is proven

## Goal

SLH-DSA key generation, signing, and verification (SHA2 and SHAKE parameter sets) earn `benchmarks/verified.toml`'s strict `✓` on x86_64 and aarch64 against FIPS 205.

## Plan

- `rind/src/mid/slhdsa.rs` is pure Rust built directly over rind's already-proven SHA-256, SHA-512, and Keccak-f (1-way, 4-way, and 8-way AVX-512) primitives.
- Write a FIPS 205 Lean specification (ADRS, WOTS+, XMSS, hypertree, FORS, `slh_keygen_internal`, `slh_sign_internal`, `slh_verify_internal`) and cross-check it against ACVP vectors.
- Prove the multi-way hash routines that `mid/slhdsa.rs` calls beyond already-proven `Keccak8Avx512.lean` and s2n-bignum's 4-way Keccak-f: SPHINCS+'s 8-way AVX2 SHA-256 and aarch64 4-way SHA-256 (and XKCP 4-way AVX2 Keccak-f if `/quest/m4/pq/slh-dsa-shake-x86.md` switches to it), in Lean on VG's ISA models with leakage contracts.
- Translate `mid/slhdsa.rs` through Aeneas to Lean, prove each FIPS 205 building block and the top-level keygen, sign, and verify APIs, pin in `proofs/Rind/{X86_64,Aarch64}/Axioms.lean`, and add `benchmarks/verified.toml` entries.

## Related

- [SLH-DSA SHAKE sets run eight-way AVX-512 Keccak-f](/quest/m2/speed/slh-dsa-shake-avx512.md) - wires the already-proven 8-way AVX-512 Keccak-f into `mid/slhdsa.rs`
- [SLH-DSA SHAKE on x86_64 uses XKCP's four-way AVX2 Keccak-f](/quest/m4/pq/slh-dsa-shake-x86.md) - covers 4-way AVX2 Keccak-f for non-AVX-512 x86_64 CPUs
