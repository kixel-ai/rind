# [S] Fix RSA double-parse in rind-aws-lc-rs, verify non-AArch64 ctgrind targets, and minor post-PR polish

## Goal

Land the small, concrete Rust, adapter, constant-time, site, and documentation fixes found auditing the 2026-12-28/29 merges ([#3163](https://github.com/kixel-ai/rind/pull/3163), [#3143](https://github.com/kixel-ai/rind/pull/3143), [#3118](https://github.com/kixel-ai/rind/pull/3118), [#3121](https://github.com/kixel-ai/rind/pull/3121), [#3144](https://github.com/kixel-ai/rind/pull/3144), [#3124](https://github.com/kixel-ai/rind/pull/3124)):

1. **Eliminate redundant full RSA key parse in `rind-aws-lc-rs` ([#3163](https://github.com/kixel-ai/rind/pull/3163)):** expose `modulus_bits(&self) -> usize` (plus `modulus(&self) -> &[u8]` and `exponent(&self) -> &[u8]` for parity with `rsa::PublicKey`) on `rind::rsa::EncryptingKey`, remove the redundant `PublicEngine::from_der` -> `RsaPublicKey::new` + Montgomery `R² mod n` precomputation inside `rind-aws-lc-rs/src/rsa.rs:1112-1126`, and add a `PublicEngine::from_pkcs1` helper in `rind-aws-lc-rs/src/rsa/engine.rs` for `RsaParameters::public_modulus_len` (`rind-aws-lc-rs/src/rsa.rs:574-583`) instead of double-checking `is_spki` (keeping all 1024-bit `rind-aws-lc-rs` loading centralized in `rsa/engine.rs` for [rsa-public-key-floor-and-pss-any-salt](/quest/m4/api-cleanup/rsa-public-key-floor-and-pss-any-salt.md)).
2. **Verify non-AArch64 Valgrind targets and clean stale `__ctgrind` docs ([#3143](https://github.com/kixel-ai/rind/pull/3143)):** run `admin/ctgrind` on `x86_64`, `armv7`, and `thumbv6m` (PR `#3143` ran AArch64 only; keep `rind/src/low/ctgrind.rs`'s `target_os = "none"` gate intact since stable `rustc 1.98.1` does not expose `target_feature = "thumb-mode"` on `thumbv6m-none-eabi`), and update stale `--features rind/__ctgrind` at `UPSTREAM.md:116` to `--cfg rind_ctgrind`.
3. **Remove latent panicking slice index ([#3118](https://github.com/kixel-ai/rind/pull/3118)):** replace `(&mut r.words[..16]).try_into()` in `rind/src/low/posint.rs:581-583` with `r.words.get_mut(0..16)?.try_into()` (matching `rsaz_words` at line 598).
4. **Tighten ML-KEM / X-Wing zeroing test and struct layout ([#3121](https://github.com/kixel-ai/rind/pull/3121)):** add `check_heap_wiped` to `rind-tests/tests/zeroing.rs:323-351` (`mlkem`) so `Box<Decoded>` is directly checked in Rust tests, and drop the redundant 32-byte `pk_x` field from `xwing::DecapKey` (`rind/src/mid/xwing.rs:47`, since `decaps` now borrows `ek` which holds `ek.pk_x`).
5. **Harden proof-anchor checks and sync same-day doc drift ([#3144](https://github.com/kixel-ai/rind/pull/3144), [#3058](https://github.com/kixel-ai/rind/pull/3058), [#3124](https://github.com/kixel-ai/rind/pull/3124)):** reserve `SECTIONS` heading slugs in `admin/bench-report`'s reserved-anchor set, assert `audit_slug` uniqueness in `admin/bench-report`'s `audit_slug` helper, add a direct `proofHref` test on a demoted `Report` in `site/src/lib/verified.test.ts:207-210`, and sync drifted references in `UPSTREAM.md:116,322,338,354-355,386,394,403` (`--cfg rind_ctgrind`, `sed` -> `normalize.py`, `.generated/Rind/` & `#3132` `MlDsa` split), `SECURITY.md:27-29,85`, and `docs/audit/{overview.md:54,scope.md:155,255}` (`rsa::Plaintext` wipe, optional `zeroize`, `site-deploy.yml`'s `actions: read`).

Non-goals: changing `rind/src/low/ctgrind.rs`'s `target_os = "none"` cfg gate (stable `rustc` does not expose `target_feature = "thumb-mode"` and no `ctgrind` job builds a Thumb-2 OS target), proving `RsaPublicKey::component_ranges` / `PublicKey::{modulus, exponent}` in Lean yet (wait until `to_pkcs1_der` moves onto `der.rs` in [der](/quest/m2/tcb/spec-grounding/der.md)), changing `sh/rustflags.sh`'s `+x` Cargo-precedence checks (already correct), or touching `README.md` lines owned by open PR [#3059](https://github.com/kixel-ai/rind/pull/3059).

## Plan

Decided 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ bundle these small verified follow-ups into one `[S]` cleanup quest so none lingers or causes silent regressions.

Implementation steps:

1. **`rind` & `rind-aws-lc-rs` fixes (`rind/src/high/oaep.rs`, `rind-aws-lc-rs/src/rsa.rs`, `rind-aws-lc-rs/src/rsa/engine.rs`, `rind/src/low/posint.rs`, `rind/src/mid/xwing.rs`, `rind-tests/tests/zeroing.rs`):**
   - Add `pub fn modulus_bits(&self) -> usize`, `pub fn modulus(&self) -> &[u8]`, and `pub fn exponent(&self) -> &[u8]` on `rind::rsa::EncryptingKey` (delegating to its inner `VerifyingKey` / cached PKCS#1 DER identically to `rsa::PublicKey`).
   - Update `rind-aws-lc-rs/src/rsa.rs:1112-1126` (`PublicEncryptingKey::new`) to take the already-validated `rind::rsa::EncryptingKey` (or `(pkcs1, bits)`) without calling `PublicEngine::from_der`, and add `PublicEngine::from_pkcs1(der)` in `rind-aws-lc-rs/src/rsa/engine.rs` called by `RsaParameters::public_modulus_len` (`rsa.rs:574-583`) so PKCS#1-only enforcement doesn't double-check `is_spki` while keeping all 1024-bit adapter parsing routed through `rsa/engine.rs`.
   - Replace `(&mut r.words[..16]).try_into()` with `r.words.get_mut(0..16)?.try_into()` in `rind/src/low/posint.rs:581-583` (obeying `admin/aeneas-lint`'s `get-mut-from` rule).
   - Drop redundant `pk_x: [u8; 32]` from `xwing::DecapKey` (`rind/src/mid/xwing.rs:47`, reading `ek.pk_x` in `decaps`, refreshing `DropCheck.lean` / `Drop/*Listing.lean` / `RindIsa/Drop.lean` if `DecapsulationKey<XWing>` shrinks by 32 B) and add `check_heap_wiped` to `rind-tests/tests/zeroing.rs:323-351`.
2. **Site/report & docs polish (`admin/bench-report`, `site/src/lib/verified.test.ts`, `UPSTREAM.md`, `SECURITY.md`, `docs/audit/{overview,scope}.md`):**
   - Reserve `SECTIONS` heading slugs in `admin/bench-report`'s reserved-anchor set, check `audit_slug` uniqueness across `full` entries in `audit_slug`, and pass a demoted `Report` directly into `proofHref` in `site/src/lib/verified.test.ts:207-210`.
   - Sync the verified drifted lines in `UPSTREAM.md` (including `--features rind/__ctgrind` -> `--cfg rind_ctgrind` at line 116), `SECURITY.md`, `docs/audit/overview.md`, and `docs/audit/scope.md`.
3. **Validate:**
   - Run `just prove lean --changed`, `admin/ctgrind` on `x86_64`, `armv7`, and `thumbv6m` (or dispatch `ctgrind.yml` scoped to those targets), `admin/bench-report-test`, site `bun test`, `rind-tests/tests/zeroing.rs`, and `just ci`.

## Hosts

- linux - runs `just prove lean --changed`, `admin/ctgrind` (x86_64/armv7/thumbv6m), and `admin/drop-listings` on Linux

## Related

- [Ground Rind.Der in an audited ASN.1/DER specification](/quest/m2/tcb/spec-grounding/der.md) - proves `RsaPublicKey::component_ranges` / `PublicKey::{modulus, exponent}` once `to_pkcs1_der` uses `der.rs`
