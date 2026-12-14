# [L] Verify reused P-521 ECDSA keys with four slices

## Goal

Extend P-256's four-slice Straus verification to P-521. Beat the current parsed-key paths and aws-lc-rs, keep one-shot verification fast and keep the same 16-point footprint. Prove P-521 end to end in Lean on x86_64 and aarch64. Add no assembly.

## Plan

Decided 2026-12-07 (maintainer, /quest-plan): Build 16 points lazily on the second verification. Eager construction slows one-shot TLS checks and eight slices would double memory and construction cost.

Decided 2026-12-12 (maintainer, /quest-run): Land each curve separately. Follow P-256 and P-384 on every backend, arm and portable included. Each P-521 `VerifyingKey` holds its point and one `ReuseCache<[Affine; 16]>`. When `get_or_build(build_slices)` returns `Some`, use the four slices. On `None` (first use or concurrent construction), use transient `public_odd_multiples()` and width-5 `public_twin_multiply`, as in `public_mul_base_add`.

Batch-invert once for the four rows of {1, 3, 5, 7} × 2^(131j) Q for j in 0..4. Split a single width-4 NAF at multiples of 131, with the top slice covering offsets 0 through 131 inclusive. Add G's comb tooth t at offset 5t of the shared doubling chain by public indexing into `CURVE_GENERATOR_PRECOMP_COMB`, with no extra doublings. Use complete public addition.

- `rind/src/mid/p521.rs:1244` produces 522 digits. The top slice reaches index 524, so zero-extend the sliced walk to 525 digits. Retain the infinity guard at `p521.rs:781-784` for `p521_jdouble`.
- `p521.rs:718-770` selects the specialized loop only on arm and portable (`rind/build.rs:16-27`). Include forced-portable trials comparing the composed path with that loop before deciding whether to generalize `low::p521_public_twin_multiply` and `low::P521Naf` to position-tagged terms or drop them for the composed path.

Prove construction, lookup and verification over `Rind/P521Group.lean`, `Rind/X86_64/P521Ecdsa.lean` and the quote-checked cache model on both targets. Update `benchmarks/verified.toml`, keeping every verification ✓ with no new assumptions beyond `Caches`/`Owns`. Run paired swole trials on fedora, desktop P- and E-cores and mini, pinning where supported. Compare `p521-ecdsa-verify-parsed` against the current path and aws-lc-rs. Check fresh-key fixed and DER rows and TLS handshakes for regressions. Run ctgrind, ct-binsec, Wycheproof and differential tests.
