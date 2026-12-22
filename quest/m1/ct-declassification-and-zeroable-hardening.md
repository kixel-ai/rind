# [M] Narrow ML-DSA rej_eta ctgrind declassification, audit signing declassifications, and make Zeroable unsafe

## Goal

Narrow `rej_eta!`'s over-broad ctgrind declassification (`rind/src/low/{x86_64,aarch64}/mldsa.rs`) from the whole secret SHAKE256 buffer to the 1-bit accept/reject verdict, change `pub(crate) trait Zeroable` (`rind/src/low/generic/zeroise.rs:26`) to `unsafe trait` so safe Rust cannot introduce zero-initialization UB, and verify whether ML-DSA signing's `c_tilde` and `w0`/`w1` declassifications (`rind/src/mid/mldsa.rs:920, 975-976`) match `mldsa-native`, `aws-lc`, and Kiltz-Lyubashevsky-Schaffner 2017 Lemma 4.3 (fixing only any confirmed divergence or documenting the exact security argument if sound).

Non-goals: weakening Argon2id's RFC 9106 data-dependent addressing declassification, changing private-key export `public_slice` calls inconsistently for a single algorithm (SLH-DSA `to_pkcs8` at `slh_dsa.rs:212` matches `ed25519.rs:204`, `ml_dsa.rs:256`, `sec1.rs:150`, and `any.rs:483`), or rewriting ML-DSA signing proofs unless an unpermitted leak is confirmed.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ narrow `rej_eta!` ctgrind declassification and make `Zeroable` an `unsafe trait`, and audit ML-DSA's `c_tilde` / `w0`/`w1` declassifications against `mldsa-native`, `aws-lc`, and KLS 2017 Lemma 4.3 before changing the signing loop.

1. **Narrow `rej_eta!` ctgrind declassification (`rind/src/low/x86_64/mldsa.rs:146-150`, `rind/src/low/aarch64/mldsa.rs:97-105`):**
   - Stop declassifying the entire secret SHAKE256 buffer (`into_public(*buf)`) under `#[cfg(any(test, feature = "__ctgrind"))]`; instead declassify only the 1-bit per-nibble accept/reject verdict (matching `rind/src/low/generic/mldsa_poly.rs:365-372`), so ctgrind still detects any leak of accepted secret `s1`/`s2` nibble values inside the assembly.
2. **Make `Zeroable` an `unsafe trait` (`rind/src/low/generic/zeroise.rs:26`):**
   - Change `pub(crate) trait Zeroable {}` to `pub(crate) unsafe trait Zeroable {}` and document the all-bits-zero validity safety invariant on every `unsafe impl Zeroable` (keeping `mid/` and `high/` `#![deny(unsafe_code)]` clean by confining `unsafe impl`s or a sealed `low` helper/macro to `low/`).
3. **Audit ML-DSA signing declassifications (`rind/src/mid/mldsa.rs:920, 975-976`) against `mldsa-native` and `aws-lc`:**
   - `mldsa.rs:924-928` cites Kiltz-Lyubashevsky-Schaffner 2017 Lemma 4.3 for revealing later check results once `z` is accepted (`w0`/`w1` at lines 975–976 are declassified *after* `z` acceptance, before `pack_hints` checks `n <= P::OMEGA`), while `c_tilde` at line 920 is declassified *before* `z` is checked so `sample_in_ball` can run.
   - Compare both points (`c_tilde` before `z`, and `w0`/`w1` before `pack_hints`'s `n <= OMEGA` check) directly against `mldsa-native` and `aws-lc` (per `AGENTS.md`: when in doubt, follow `aws-lc-rs`).
   - If `mldsa-native` and `aws-lc` match `rind`'s declassification points and KLS Lemma 4.3 covers both, record the exact citations and rationale in `mldsa.rs` comments without churning the signing loop or proofs. If either leaks more than `mldsa-native`/`aws-lc` permit on rejected attempts, close the gap within the 3% speed budget (or surface a `Maintainer:` decision if closing it costs >3% or requires a proof rewrite).
4. **Verify:** run `just check`, `just ci`, `admin/ctgrind` on ML-DSA, `rind-tests` `zeroing`, and scoped Lean checks for any edited ML-DSA Rust.

## Role

- advice - evaluating ML-DSA rejection-sampling declassifications against KLS 2017 / `mldsa-native` and confining `unsafe trait Zeroable` require careful security judgment

## Related

- [Align README and site claims with verified reality](/quest/m1/pre-announcement-claims-audit.md) - updates CT and dependents' debug-build documentation
