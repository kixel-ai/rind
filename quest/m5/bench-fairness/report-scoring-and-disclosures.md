# [M] Make README/report scoring family-weighted and surface DIT, ML-DSA cache, and HMAC reused-key rows

## Goal

`admin/bench-report`, `README.md`, `docs/benchmarks.md`, and `site` report an honest family-weighted TLS 1.3 geometric mean with unambiguous multiplier phrasing, show direct rival ratios on Apple Silicon `Without a DIT guard` rows (including expanded `rustls` DIT-per-call coverage), split ML-DSA cached-key verify from load+verify in the README summary, and expose HMAC `reused_key` rows in the report.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`):

- ✅ Headline scoring & phrasing: switch `readme_benchmarks` from unweighted row-count geometric mean to a **family-weighted geometric mean** over the shared TLS set (equal weight per primitive family instead of weighting by row count), replace `"121% faster"` wording with unambiguous multiplier phrasing (e.g. `1.4× faster than aws-lc-rs`, naming `aws-lc-rs`, `BoringSSL`, and `OpenSSL` when present), and keep `site/src/lib/landing.ts` green (rejected: pairwise all-TLS geometric means; keeping unweighted row-count mean).
- ✅ Apple Silicon DIT transparency: keep `Dit::hold()` as the primary `rind` row (matching MoQ), populate real rival ratios on README's `Without a DIT guard` row instead of dashes, and expand `dit_per_call` coverage for `rustls` (rejected: running `rind-rustls` without `Dit::hold()` by default; footnote-only).
- ✅ ML-DSA & HMAC reporting: split ML-DSA in README into `verify (cached key)` vs `load + verify` (noting `rind::ml_dsa::PublicKey`'s ~65 KB lazy `Â` cache tradeoff) and expose HMAC `reused_key` rows in `admin/bench-report` (rejected: keeping ML-DSA collapsed in README; leaving `reused_key` out of `OPERATIONS`).

Implementation checklist:

- **Family-weighted geometric mean:** In `admin/bench-report`, compute the headline `TLS 1.3 overall` ratio over `shared_tls` by taking the geometric mean per primitive family first (each family in `TLS` represented in `common` gets equal weight, rather than giving AES-GCM 12/34 rows and X25519 1/34), then the geometric mean across families, and update `columns()`'s speed tiebreaker (`admin/bench-report:2335`) to use the same family-weighted metric while keeping its existing `rustls`-provider and TLS-coverage priority. Update the explanatory second paragraph in `readme_benchmarks` so it accurately states both family count and matched-case/CPU counts while preserving the 2-paragraph structure asserted by `site/src/lib/landing.ts` (`performance.length === 2`).
- **Unambiguous multiplier phrasing:** Replace `round(100 * (ratio - 1))` (`"% faster"`) in `admin/bench-report`'s `readme_benchmarks` intro with multiplier phrasing that preserves the faster / slower / within-1% branches (e.g. `1.4× faster than …` when `ratio > 1.005`, `1.03× slower than …` using `1 / ratio` when `ratio < 0.995`, and `within 1% of …` otherwise). Include `"boringssl"` alongside `"aws-lc-rs"` and `"openssl"` in the headline library list (skipping any library absent from the report data, so this quest lands cleanly before or after [boringssl-benchmarks](/quest/m5/bench-fairness/boringssl-benchmarks.md)).
- **`Without a DIT guard` rival ratios & `rustls` DIT coverage:**
  - In `admin/bench-report`, reuse the existing `ranked_against` pairing (`admin/bench-report:1976-1984`, which already pairs `dit-per-call/<op>` `rind` measurements with rivals' baseline `<op>` timings) from `measured_cases` and `readme_benchmarks` so README ratios and gap ranking share one implementation and `Without a DIT guard` shows real rival ratios instead of `-`.
  - In `rind-bench/benches/rustls.rs`, expand `mod dit_per_call` beyond the single `aes128-gcm/64B` record row to cover representative `rustls-records` sizes/ciphers (e.g. `aes128-gcm` and `chacha20poly1305` at `64B` and `1KB`, plus `rustls-full-handshake-group/x25519`) and register them in `admin/bench-report`'s `OTHER["Without a DIT guard"]`.
- **ML-DSA cached-key split in README:** Split ML-DSA summary rows in `admin/bench-report` so cached-key verify (`mldsa*-verify`) and load+verify (`mldsa*-load-verify`) appear separately (or with clear labels and a concise note in `README.md` / `docs/benchmarks.md` disclosing `rind::ml_dsa::PublicKey`'s ~65 KB lazy `Â` matrix cache on ML-DSA-87).
- **HMAC `reused_key` rows:** Add HMAC `reused_key` operation templates (`hmac-sha{bits}/{lib}/reused-key/{size}` matching `rind-bench/benches/hmac.rs`) under `OTHER` (non-TLS, since TLS 1.3 keys its HMACs per derivation) so reused-key HMAC appears clearly in the report without altering the TLS 1.3 headline family set.
- **Tests & site verification:** Update `admin/bench-report-test`, re-render `README.md` / `docs/benchmarks.md` from existing committed benchmark inputs (or verify `--check`), and run `site` tests/build (`site/src/lib/landing.ts`, `site/src/lib/benchmarks.ts`) and `just ci`. Note open PRs [kixel-ai/rind#1982](https://github.com/kixel-ai/rind/pull/1982) and [kixel-ai/rind#2015](https://github.com/kixel-ai/rind/pull/2015) also touch `admin/bench-report` and `site/src/lib/benchmarks.ts`.

## Related

- [Harness parity and timing-window checks](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - adds remaining library implementations for HMAC `reused_key`
- [Add BoringSSL benchmarks in a separate rind-bench-boring crate](/quest/m5/bench-fairness/boringssl-benchmarks.md) - supplies BoringSSL data for the headline and tables
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - regenerates all host numbers with the updated scoring
