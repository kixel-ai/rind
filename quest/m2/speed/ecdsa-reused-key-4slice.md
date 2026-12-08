# [L] Reused NIST ECDSA keys verify with a 4-slice Straus table and precomputed G

## Goal

Reused P-256, P-384, and P-521 `VerifyingKey`s lazily cache a 16-point 4-slice Straus table (matching today's 16-point cache size) on their second verification and pair it with variable-time lookups into the existing `CURVE_GENERATOR_PRECOMP` to cut doublings 4x (targeting roughly 1.7x to 2.0x faster reused-key verification), proven end to end in Lean for P-256 and P-384 with zero new assembly while keeping one-shot verification on its current fast path.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ lazily build the 16-point 4-slice table on the second verification, keeping `pyca/verified-garbage`'s uncached verification on a key's first call and reusing the exact 16-point cache footprint (rejected: eager build on the first verification, which slows one-shot TLS leaf checks by ~1.5x; larger 30-point 8-slice cache, which doubles memory and build cost for ~10% extra speed; dropping).

- **Table layout (16 affine points per reused key):** Replace the current `odd_multiples` (`1P..15P`) + `more_odd_multiples` (`17P..31P`) cache in `rind/src/mid/p256.rs`, `rind/src/mid/p384.rs`, and `rind/src/mid/p521.rs` with four slices `{1, 3, 5, 7} * 2^(k*j) * Q` for `j = 0..4` (`k = 64` for P-256, `k = 96` for P-384, `k = 131` for P-521), built with one Montgomery batch inversion via `ReuseCache::get_or_build`. Keep one-shot verification fast: on P-256 and P-384 where `pyca/verified-garbage`'s `vg_verify` / `vg_ecdsa_verify` runs, call VG while the `ReuseCache` is unpopulated (matching P-384 aarch64's existing `get_or_build(...).is_none()` pattern), so one-shot keys never pay the ~0.8x table build.
- **Generator term `u1 * G`:** Add a variable-time direct-index path over the already-committed `CURVE_GENERATOR_PRECOMP` tables (0 doublings and ~36 mixed additions on P-256; 4 doublings and ~76 or ~104 mixed additions on P-384 and P-521), removing constant-time table scans for public `u1`. Combine `u1 * G` and `u2 * Q` (64 / 96 / 131 doublings, width-4 NAF over the four slices of `Q`) using the existing proven add-then-check `public_add_affine` / `montjmixadd` routines with zero new assembly.
- **Proofs:** Prove the 4-slice table construction, variable-time generator lookup, and combined verification in Lean under `proofs/Rind/X86_64/` and `proofs/Rind/Aarch64/` for P-256 and P-384 over `Rind/NistGroup.lean` and the quote-checked `ReuseCache` model, keeping every `p256-ecdsa-verify*` and `p384-ecdsa-verify*` `✓` in `benchmarks/verified.toml` green (no new `Cached` hypothesis). Keep `mid/p521.rs` Aeneas-translatable so `/quest/m4/verified/p521.md` proves it cleanly.
- **Verification and benchmarks:** Measure paired before/after timings with `swole` on `nixos`, `desktop` (P-cores and E-cores), and `mini` for both parsed/reused (`p256-ecdsa-verify`, `p384-ecdsa-verify`, `p521-ecdsa-verify`) and one-shot (`UnparsedPublicKey` / TLS handshake) rows, confirming zero one-shot regression and keeping `ctgrind`, `ct-binsec`, Wycheproof, and differential tests against `aws-lc-rs` green.

## Required

- [ReuseCache has a quote-checked hand model](/quest/m1/tls-pq-proofs/reuse-cache-model.md) - ensures the new reused-key cache enters Lean on the quote-checked model without adding a `Cached` assumption

## Related

- [P-521 ECDH and ECDSA are proven on x86_64 and aarch64](/quest/m4/verified/p521.md) - proves P-521's 4-slice verification alongside P-521's other operations
