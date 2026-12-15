# [L] Add BoringSSL benchmarks in a separate rind-bench-boring crate

## Goal

Add BoringSSL as a first-class compared and gated benchmark library across all supported primitives via a separate unpublished `rind-bench-boring` workspace crate (avoiding C symbol collisions with `openssl-sys`), wired into `admin/bench-report`, the weekly benchmark gate (`benchmarks/gaps.toml`), `README.md` (including the headline and `shared_tls` intersection), and `docs/benchmarks.md`.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`):

- ✅ Architecture & scope: create a separate unpublished `rind-bench-boring` crate linking latest `boring` / `boring-sys` (with zero `openssl-sys` in its dependency graph so BoringSSL's unprefixed `EVP_*`/`AES_*`/`SHA256` C symbols never collide with OpenSSL), covering every primitive BoringSSL supports in `rind`'s benchmark suite using reused handles/contexts (rejected: TLS-only subset; patching `boring-sys` with `BORINGSSL_PREFIX` inside `rind-bench`; dropping BoringSSL).
- ✅ Ranking & headline: rank BoringSSL in `admin/bench-report gate` and `benchmarks/gaps.toml` under the existing 1.10× speed-bar rule (matching `AGENTS.md`), include BoringSSL in the `README.md` table and `shared_tls` intersection, and include `BoringSSL` beside `aws-lc-rs` and `OpenSSL` in the README headline sentence (rejected: keeping BoringSSL out of the README headline; display-only without gating).
- Note: this explicitly reopens and extends the 2026-11-09 settled library list recorded in [bench-report-refresh](/quest/m5/bench-report-refresh.md). BoringSSL has no `rustls` provider, so it covers primitives only (like `libcrux` and `verified-garbage`).

Implementation checklist:

- **Workspace crate `rind-bench-boring`:**
  - Add unpublished `rind-bench-boring` (`publish = false`, `rust-version = "1.95"` matching `rind-bench`) to the workspace `Cargo.toml`, depending on `rind`, `swole` (same pinned rev as `rind-bench/Cargo.toml`), and latest `boring` / `boring-sys` from crates.io, with **no** `openssl` or `openssl-sys` dependency.
  - Extract or share tiny bench fixture helpers (`Buf`, `AEAD_ROWS`, `SIZES`, `Open`, `restore`, `der_signature`) if helpful, or keep a minimal shared helper module so benchmark inputs/sizes/alignment match `rind-bench` byte-for-byte.
  - Verify `flake.nix` dev shells (`x86_64-linux`, `aarch64-linux`, `aarch64-darwin`) provide every build dependency `boring-sys` needs (`cmake`, `libclang`/clang, C++ toolchain, perl/go if required by `boring-sys`) without uncached ad-hoc host tool lookups.
- **Fair primitive benchmarks (reused handles, zero unnecessary setup/allocs, matched `swole` windows):**
  - Cover every primitive BoringSSL supports in `rind`'s suite using direct reused BoringSSL C/Rust handles (`EVP_AEAD_CTX`, `EVP_MD_CTX`, `HMAC_CTX`, `HKDF`, `EVP_HPKE_CTX`, `EVP_PKEY`, `MLKEM*`, `MLDSA*`, `SLHDSA*` where exposed, `AES_KEY` / `EVP_CIPHER_CTX`):
    - AEAD: AES-128-GCM, AES-256-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305 (seal, open with `restore`, key setup, all `AEAD_ROWS` sizes)
    - Hashes & KDF/MAC: SHA-256, SHA-384, SHA-512, HMAC (one-shot and `reused_key`), HKDF (`extract-expand`, `expand`)
    - Curves & signatures: X25519, Ed25519, P-256, P-384, P-521 (keygen, ECDH, ECDSA sign/verify), RSA-2048/3072/4096 (sign/verify/encrypt/decrypt)
    - Post-quantum & HPKE: ML-KEM-512/768/1024, ML-DSA-44/65/87 (verify and load+verify), SLH-DSA (if exposed by pinned BoringSSL), HPKE (X25519 + AES-128-GCM setup/seal/open)
    - Symmetric ciphers / QUIC: AES-CTR, AES-CBC, QUIC header protection (AES-128, AES-256, ChaCha20)
  - Verify every BoringSSL benchmark's cryptographic output against `rind` in setup so misconfigured FFI fails loudly.
  - Assert every non-`before` benchmark returns a `!needs_drop` type so `swole` uses identical `"sample"` timing windows as `rind-bench`.
- **Harness, report, CI, and gate wiring:**
  - Add `"boringssl"` (`"BoringSSL"`) to `admin/bench-report`'s `LIBRARIES`, `COLUMNS`, `CRATES` (`["boring", "boring-sys"]`), and headline comparisons (`aws-lc-rs`, `BoringSSL`, `OpenSSL`).
  - Update `admin/bench-report collect` to run `cargo swole` against both `rind-bench` and `rind-bench-boring` and merge results cleanly.
  - Update `.github/workflows/bench.yml` and `sh/select-jobs.sh` so weekly/dispatched bench runs build and run `rind-bench-boring` alongside `rind-bench`, and `admin/bench-report gate` enforces the 1.10× speed-bar rule against BoringSSL (triaging any genuine >1.10× gaps into `benchmarks/gaps.toml` or follow-up issues).
  - Verify `site/src/lib/benchmarks.ts` and `admin/bench-report-test` handle the new `"boringssl"` library column cleanly.
  - Check: `just ci` passes, `cargo swole` runs `rind-bench-boring` cleanly on Linux and macOS, and `admin/bench-report render` + `gate` succeed on merged outputs.

## Related

- [Make README/report scoring family-weighted and surface DIT, ML-DSA cache, and HMAC reused-key rows](/quest/m5/bench-fairness/report-scoring-and-disclosures.md) - updates README headline phrasing and family-weighted scoring
- [Harness parity and timing-window checks](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - timing-window fairness invariant to uphold in `rind-bench-boring`
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - collects BoringSSL timings across all 6 hosts
