# [L] Add BoringSSL benchmarks in a separate rind-bench-boring crate

## Goal

Add BoringSSL as a first-class compared and gated benchmark library across all supported primitives via a separate unpublished `rind-bench-boring` workspace crate (avoiding C symbol collisions with `openssl-sys`), wired into `admin/bench-report`, the weekly benchmark gate (`benchmarks/gaps.toml`), `README.md` (including the headline and `shared_tls` intersection), and `docs/benchmarks.md`.

## Plan

Decided 2026-12-14 (maintainer, `/quest-plan`):

- ✅ Architecture & scope: create a separate unpublished `rind-bench-boring` crate linking latest `boring` / `boring-sys` (with zero `openssl-sys` in its dependency graph so BoringSSL's unprefixed `EVP_*`/`AES_*`/`SHA256` C symbols never collide with OpenSSL), covering every primitive BoringSSL supports in `rind`'s benchmark suite using reused handles/contexts (rejected: TLS-only subset; patching `boring-sys` with `BORINGSSL_PREFIX` inside `rind-bench`; dropping BoringSSL).
- ✅ Ranking & headline: rank BoringSSL in `admin/bench-report gate` and `benchmarks/gaps.toml` under the existing 1.10× speed-bar rule (`admin/bench-report`'s `SLOWER` and [bench-report-refresh](/quest/m5/bench-report-refresh.md)), include BoringSSL in the `README.md` table and `shared_tls` intersection, and include `BoringSSL` beside `aws-lc-rs` and `OpenSSL` in the README headline sentence (rejected: keeping BoringSSL out of the README headline; display-only without gating).
- Note: this explicitly reopens and extends the 2026-11-09 library list in [bench-report-refresh](/quest/m5/bench-report-refresh.md); update `bench-report-refresh.md`'s settled library list in the PR that lands `rind-bench-boring` (not earlier, so minor-release refreshes never block before `rind-bench-boring` exists). BoringSSL has no `rustls` provider, so it covers primitives only (like `libcrux` and `verified-garbage`).

Implementation checklist:

- **Workspace crate `rind-bench-boring`:**
  - Add unpublished `rind-bench-boring` (`publish = false`, `rust-version = "1.95"` matching `rind-bench`) to the workspace `Cargo.toml`, depending on `rind`, `swole`, and latest `boring` / `boring-sys` from crates.io, with **no** `openssl` or `openssl-sys` dependency.
  - Move `swole` into `[workspace.dependencies]` so `rind-bench` and `rind-bench-boring` share one harness pin in lockstep with `flake.lock` (updating the comment in `flake.nix`).
  - Expose `rind-bench/benches/common/mod.rs` as `rind-bench`'s library target (with `bench = false`; `openssl` is a dev-dependency of `rind-bench`, so Cargo excludes it when `rind-bench-boring` depends on `rind-bench`) so `Buf`, `AEAD_ROWS`, `SIZES`, `Open`, `restore`, and `der_signature` stay identical with zero duplication.
  - Verify `flake.nix` dev shells (`x86_64-linux`, `aarch64-linux`, `aarch64-darwin`) provide every build dependency `boring-sys` needs (`cmake`, `libclang`/clang, C++ toolchain, perl/go if required by `boring-sys`) without uncached ad-hoc host tool lookups.
- **Fair primitive benchmarks (reused handles, zero unnecessary setup/allocs, matched `swole` windows):**
  - Cover every primitive exposed by the pinned `boring`/`boring-sys` release in `rind`'s suite using direct reused BoringSSL C/Rust handles (`EVP_AEAD_CTX`, `EVP_MD_CTX`, `HMAC_CTX`, `HKDF`, `EVP_HPKE_CTX`, `EVP_PKEY`, `MLKEM*`, `MLDSA*`, `SLHDSA*` where exposed, `AES_KEY` / `EVP_CIPHER_CTX`):
    - AEAD: AES-128-GCM, AES-256-GCM, ChaCha20-Poly1305, XChaCha20-Poly1305 (seal, open with `restore`, key setup, all `AEAD_ROWS` sizes)
    - Hashes & KDF/MAC: SHA-256, SHA-384, SHA-512, HMAC (one-shot and `reused_key`), HKDF (`extract-expand`, `expand`)
    - Curves & signatures: X25519, Ed25519, P-256, P-384, P-521 (keygen, ECDH, ECDSA sign/verify), RSA-2048/3072/4096 (sign/verify/encrypt/decrypt)
    - Post-quantum & HPKE: ML-KEM (all parameter sets exposed by pinned `boring-sys`, e.g. 768 and 1024), ML-DSA (all exposed parameter sets, verify and load+verify), SLH-DSA (if exposed by pinned BoringSSL), HPKE (X25519 + AES-128-GCM setup/seal/open, matching `hpke.rs`'s `Fresh` untimed-drop pattern on `open`)
    - Symmetric ciphers / QUIC: AES-CTR, AES-CBC, QUIC header protection (AES-128, AES-256, ChaCha20)
  - Verify every BoringSSL benchmark's cryptographic output against `rind` in setup so misconfigured FFI fails loudly.
  - Ensure every BoringSSL bench matches the `swole` timing window (`sample` vs `call`) of the corresponding `rind` row (including `call` on `before = restore` AEAD open rows and `Fresh` HPKE open rows, and `sample` with `!needs_drop` returns on all other rows).
- **Harness, report, CI, and gate wiring:**
  - Add `"boringssl"` (`"BoringSSL"`) to `admin/bench-report`'s `LIBRARIES`, `COLUMNS`, `CRATES` (`["boring", "boring-sys"]`), `COMPARED`, `BASELINES`, `bench_versions` (so it walks `rind-bench-boring`'s Cargo.lock entries too), `bench_names`, and headline comparisons (`aws-lc-rs`, `BoringSSL`, `OpenSSL`).
  - Update `admin/bench-report collect` to run `cargo swole` against both `rind-bench` and `rind-bench-boring` and merge results cleanly.
  - Update `.github/workflows/bench.yml` (`-p rind-bench` invocations and bench path parsing) and `sh/bench-select.sh` so weekly and dispatched `-f benches=...` runs discover and execute `rind-bench-boring` targets alongside `rind-bench`.
  - Gate BoringSSL on **native** CPU rows initially (just as `ring` sits out feature-denied portable rows), since BoringSSL ignores AWS-LC's `OPENSSL_armcap` / `AWS_LC_SYS_NO_ASM` denial switches; enable feature-denied tiers only if BoringSSL's own feature-denial switches are wired and verified. Enforce the 1.10× speed-bar rule via `admin/bench-report gate` and triage any genuine >1.10× gaps into `benchmarks/gaps.toml` or follow-up issues.
  - Update [bench-report-refresh](/quest/m5/bench-report-refresh.md)'s settled library list in the same PR to include BoringSSL once `rind-bench-boring` lands.
  - Verify `site/src/lib/benchmarks.ts` and `admin/bench-report-test` handle the new `"boringssl"` library column cleanly.
  - Check: `just ci` passes, `cargo swole` runs `rind-bench-boring` cleanly on Linux and macOS, and `admin/bench-report render` + `gate` succeed on merged outputs.

## Related

- [Make README/report scoring family-weighted and surface DIT, ML-DSA cache, and HMAC reused-key rows](/quest/m5/bench-fairness/report-scoring-and-disclosures.md) - updates README headline phrasing and family-weighted scoring
- [Harness parity and timing-window checks](/quest/m5/bench-fairness/harness-parity-and-window-check.md) - timing-window fairness invariant to uphold in `rind-bench-boring`
- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - collects BoringSSL timings across all 6 hosts
