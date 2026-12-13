# [L] Verify reused P-384 and P-521 ECDSA keys with four slices

## Goal

Extend P-256's four-slice Straus verification to P-384, then P-521. Beat the current parsed-key paths and aws-lc-rs, keep one-shot verification fast and keep the same 16-point footprint. Prove each curve end to end in Lean on x86_64 and aarch64, including P-521. Add no assembly.

## Plan

Decided 2026-12-07 (maintainer, /quest-plan): Build 16 points lazily on the second verification. Eager construction slows one-shot TLS checks and eight slices would double memory and construction cost.

Decided 2026-12-12 (maintainer, /quest-run): Use the same dispatch on every curve and backend, arm and portable included. Each `VerifyingKey` holds its point and one `ReuseCache<[Affine; 16]>`. When `get_or_build(build_slices)` returns `Some`, take the four-slice path. On `None` (first use or concurrent construction), use pyca/verified-garbage (VG) where available, otherwise transient `public_odd_multiples()` and width-5 `public_twin_multiply`, as in `public_mul_base_add`.

Decided 2026-12-12 (maintainer, /quest-run): Land P-256, P-384 and P-521 in separate PRs, each with its own measurement gate, proofs and `benchmarks/verified.toml` claims. P-256 uses one signed public generator walk over 37 seven-bit rows on x86_64 or 43 six-bit rows elsewhere (at most 37 or 43 generator additions to an existing sum). Its top slice includes offset 64. Describe VG on P-256 and x86_64 P-384 as running only until a key's multiples are ready, updating each claim in its curve's PR.

Decided 2026-12-12 (maintainer, /quest-run): For each remaining curve, batch-invert once for the four rows of {1, 3, 5, 7} × 2^(kj) Q for j in 0..4. Split a single width-4 NAF at multiples of k, with the top slice covering offsets 0 through k inclusive. Add G's comb tooth t at offset 5t of the shared doubling chain by public indexing into `CURVE_GENERATOR_PRECOMP_COMB`, with no extra doublings. Use the existing complete public addition paths.

Decided 2026-12-12 (maintainer, /quest-run): For P-521 measure the composed path against the specialized loop. Generalize `low::p521_public_twin_multiply` and `low::P521Naf` to position-tagged terms or drop them for the composed path based on those measurements.

1. P-384 (k = 96, 97 columns). Prove construction, lookup and verification over `Rind/NistGroup.lean` and the quote-checked cache model. Rewrite this quest for P-521 when P-384 lands.
2. P-521 (k = 131). Prove the result over `Rind/P521Group.lean` and `Rind/X86_64/P521Ecdsa.lean` on both targets.

For each PR, keep every verification ✓ with no new assumptions beyond `Caches`/`Owns`. Run paired, pinned swole trials on nixos, desktop P- and E-cores and mini. Compare `p{384,521}-ecdsa-verify-parsed` against the current path (including VG) and aws-lc-rs. Check the fresh-key fixed and DER rows and TLS handshakes for regressions. Run ctgrind, ct-binsec, Wycheproof and differential tests.
