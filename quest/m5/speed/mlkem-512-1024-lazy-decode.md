# [M] Defer ML-KEM-512/1024 A^T decoding with stack streaming and lazy ReuseCache

## Goal

Eliminate the eager `Box<Decoded>` heap allocation (2.5–9 KiB) from `EncapKey::from_bytes` (`rind/src/mid/mlkem.rs::parse_mitigated`) for ML-KEM-512 and ML-KEM-1024 so one-shot ephemeral encapsulations (TLS handshakes and `mlkem{512,1024}_encaps` benchmarks) run zero-allocation by streaming `A^T` on the stack, while lazily caching `Decoded` via `low::ReuseCache` on repeated encapsulations under the same `EncapKey`.

Non-goals: changing ML-KEM-768's VG fast path, adding new assembly or SIMD intrinsics, or altering `rind::kem`'s public API.

## Plan

Measured 2026-12-25: [a prototype of steps 1 and 2](https://github.com/steelhead99x/rind/commit/8b43243e4670e4a1420f1469cb6af758374821c3) says the heap is not what one-shot encapsulation pays for: sampling the matrix is, and it still happens. Change in time per operation against `12c238ad40` on a Ryzen AI 9 HX 470 (Zen 5), pinned, the median of 11 alternating runs:

| | ML-KEM-512 | ML-KEM-1024 | 512 without AVX-512 | 1024 without AVX-512 |
|---|---|---|---|---|
| Parse, encapsulate once | −0.7% | −1.6% | −1.2% | −1.0% |
| Parse, encapsulate twice | +27.1% | +45.9% | +25.2% | +51.6% |
| Encapsulate again, form kept | +1.2% | +0.8% | −1.9% | −0.2% |

A second use samples the matrix again, to keep it. The public type cannot tell which keys are used once. ML-KEM-768 encapsulates faster than ML-KEM-512 because VG's routine runs it: removing the allocation moves ML-KEM-512 by about 1%. The prototype's ML-KEM unit tests pass; its proofs were not attempted.

Decided 2026-12-24 (maintainer, `/quest-plan`): ✅ defer `A^T` sampling out of `EncapKey::new` on ML-KEM-512/1024 — stream `A` on the stack for one-shot encapsulation and cache `Decoded` lazily via `low::ReuseCache` on reuse (rejected: always streaming without `ReuseCache`; keeping eager `Box<Decoded>`).

Implementation steps:

1. **Defer `Box<Decoded>` in `EncapKey::parse_mitigated`:**
   - Today `parse_mitigated` validates `t_hat` mod `q`, then eagerly allocates `Box<Decoded>` and samples the entire `K * K` transposed matrix `A^T` even though ephemeral TLS servers and `rind-bench`'s `mlkem{512,1024}_encaps` call `encapsulate()` once and immediately drop the key (causing `ML-KEM-512 encaps` at 6.29 µs to run slower than `ML-KEM-768 encaps` at 5.77 µs on `azure-x64`).
   - Change `EncapKey<P>`'s cached decoded state to use `low::ReuseCache<Option<Box<Decoded<P>>>>` (matching `mldsa.rs`'s `verify_internal` pattern), so `EncapKey::from_bytes` validates `t_hat` mod `q` and stores only `bytes` (+ `h_ek` / `t_hat_coeffs` or re-decodes `t_hat` cheaply on stack) with zero heap allocation.
   - Note `EncapKey` implements `Clone` (used by `high::kem::EncapsulationKey`): `Clone` initializes a fresh empty `ReuseCache` (or shares/clones without leaking secret state, since `EncapKey` is public).
2. **Zero-alloc stack-streamed one-shot `kpke_encrypt`:**
   - When `ReuseCache::get_or_build` returns uncached (first use), stream `A^T * r` by full Keccak batch on the stack rather than one row at a time (avoiding half-idle Keccak lanes in `rind/src/mid/mlkem/sample_ntt.rs`): sample all 4 polynomials (2 KiB stack) in a single `sample_poly_ntt_4x` call for ML-KEM-512, and 8 polynomials (two rows, 4 KiB stack) per `sample_poly_ntt_8x` call on AVX-512 (or 4 polynomials / one row on 4-way tiers) for ML-KEM-1024, accumulating directly into the dot product with zero heap allocation and small `opt-level = 0` debug stack frames.
   - On subsequent calls against the same `EncapKey`, `ReuseCache` populates and reuses `Box<Decoded<P>>`.
   - Ensure `DecapKey` decapsulation (`decaps_with`) continues to perform well without regressing `mlkem{512,1024}_decaps` or `keygen`.
3. **Proofs and verification:**
   - Add a private ML-KEM `ReuseCache` invariant module audited by `admin/lean-modules` (following `thin-rust-hand-models.md` Slice 17's contract pattern for ECDSA and ML-DSA) and prove the streamed `kpke_encrypt` equivalent to FIPS 203 over Aeneas's translation (`MlKemKem.lean`, `KemModel.lean`, x86_64/AArch64/Portable).
   - Verify with `admin/prove lean --changed`, `admin/loom` (if `ReuseCache` usage introduces any new contract surface), `admin/ctgrind`, `admin/ct-binsec`, `rind-tests/tests/zeroing.rs`, ML-KEM KAT/Wycheproof tests, paired `swole` benchmarks (`mlkem512`, `mlkem768`, `mlkem1024`), and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Waiting

- Maintainer: drop this quest, or keep it for the allocation alone and accept the cost of a second use. The numbers above favour dropping it.

## Related

- [Zero-alloc ML-DSA sign/verify and persistent interleaved 8-way Keccak](/quest/m5/speed/mldsa-zero-alloc-and-keccak-reuse.md) - persistent interleaved 8-way Keccak also speeds up ML-KEM-512/1024 matrix sampling
- [Deduplicate ML-KEM ek storage and shrink rind-rustls hybrid KX allocations](/quest/m5/speed/rustls-kx-and-mlkem-ek-dedup.md) - touches `DecapKey`/`EncapKey` ownership in `mid/mlkem.rs`
- [Reduce ML-KEM debug stack usage in encaps_mitigated and mlkem768_vg](/quest/m4/mlkem-debug-stack.md) - tracks `opt-level = 0` debug stack frames in `mid/mlkem.rs`
