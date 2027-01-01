# [S] Audit and fix adapter parity candidates, PEM upfront allocation bounds, and README notes

## Goal

Fix confirmed resource-bounding/ordering bugs and README gaps across `rind-object-store`, `rind-jsonwebtoken`, `rind-aws-lc-rs`, and `rind-ring`, and resolve four remaining parity candidates strictly by live differential testing against `ring 0.17` and `aws-lc-rs 1.20` (changing behavior only where a live differential test proves an upstream divergence):

1. **Confirmed fixes & README parity notes:**
   - `rind-object-store/src/pem.rs:55` (`first_key`): cap upfront `base64` `Vec::with_capacity` at `pem.len().min(MAX_SECTION).saturating_add(3)` so `MAX_SECTION` actually bounds upfront allocation on inputs without PEM markers.
   - `rind-aws-lc-rs`: check `ciphertext.len() >= key_size_bytes()` before RSA-OAEP encryption in `OaepPublicEncryptingKey::encrypt` (`rind-aws-lc-rs/src/rsa.rs:1158-1172`), avoid encoding `to_pkcs8()` before returning `Err` in `PrivateEngine::to_sec1` for X25519 (`rind-aws-lc-rs/src/agreement/engine.rs:60-68`), and avoid copying `*self.key` in `rind-aws-lc-rs/src/key_wrap.rs:150,170,198,224`.
   - Sync adapter README parity docs: update `rind-jsonwebtoken/README.md` (strict SPKI parsing / no trailing bytes for EdDSA and RSA, `id-RSASSA-PSS` refusal, and 1017–8192-bit RSA bounds) and `rind-object-store/README.md` (refusal of trailing bytes after PKCS#8/PKCS#1 DER).
2. **Differential parity checks (fix only where a live differential test against upstream fails):**
   - `rind-ring` vs `ring 0.17`: RSA PKCS#8 OIDs (`rind-ring/src/rsa.rs:19-24` accepting `id-RSAES-OAEP` / `id-ea-rsa` where `ring` accepts only `rsaEncryption`, coordinating with [PR #3171](https://github.com/kixel-ai/rind/pull/3171)) and `open_in_place_separate_tag` / `open_within` failure-zeroing slice range when `start > 0` (`rind-ring/src/aead.rs:274-282`).
   - `rind-aws-lc-rs` vs `aws-lc-rs 1.20`: `EcdsaKeyPair::from_private_key_and_public_key` error classification on matching non-fixed-width scalars (`rind-aws-lc-rs/src/signature.rs:880-890`), `PssOnly::new` modulus-range error classification on `id-RSASSA-PSS` SPKIs (`rind-aws-lc-rs/src/rsa/pss.rs:52-54`), and `open_within` failure-zeroing slice range when `start > 0` (`rind-aws-lc-rs/src/aead.rs:417-423`).

Non-goals: introducing a shared published adapter-helper crate (adapters stay independent per crates.io semver/supply-chain policy), changing behavior already verified to match upstream (`rind-rcgen`'s `TryFrom<&PrivatePkcs8KeyDer>` and `pem::decode`, `rind-ring`'s `EcdsaKeyPair::from_pkcs8` missing-public-key and `pkcs8_v1_only` error ordering, `io::der::small_nonnegative_integer`, `Counter32/64::advance`, `TlsAesGcm::extract_keys`, `rind-dimpl/src/spki.rs`), or adding new fuzz targets (owned by [expand-adapter-and-primitive-fuzz-coverage](/quest/m4/expand-adapter-and-primitive-fuzz-coverage.md)).

## Plan

Decided 2026-12-31 (Orchestrator, `/quest-plan` bug-hunt audit): ✅ fix confirmed adapter cleanups/README gaps in place rather than extracting a shared published crate, drop all candidates already matching upstream (`rcgen 0.14.12`, `pem 4.0.1`, `ring 0.17.14`, `aws-lc-rs 1.20.0`), and require a live differential test against each upstream dev-dependency before changing any remaining parity behavior (rejected: creating a shared published adapter helper crate; changing code without a failing differential test).

Implementation steps:

1. **Apply confirmed fixes and README updates:**
   - Bound `rind-object-store/src/pem.rs:55`'s upfront `Vec::with_capacity` to `pem.len().min(MAX_SECTION).saturating_add(3)` and add a unit test.
   - Apply the `OaepPublicEncryptingKey::encrypt`, `PrivateEngine::to_sec1`, and `key_wrap.rs` cleanups in `rind-aws-lc-rs`.
   - Update `rind-jsonwebtoken/README.md` and `rind-object-store/README.md` with the strict-parsing notes.
2. **Differentially test and resolve the four remaining `rind-ring` / `rind-aws-lc-rs` candidates:**
   - Add differential tests in `rind-ring/tests/it/` and `rind-aws-lc-rs/tests/it/` against `ring` and `aws-lc-rs` for each item in Goal §2.
   - Keep the test in every case; change adapter implementation only where the live differential test proves a real divergence from upstream.
3. **Verify:**
   - Run `just ci`, `admin/adapter-api`, and `admin/ctgrind adapters`.

## Hosts

- linux - runs `admin/ctgrind adapters`, `admin/adapter-api`, and `just ci`

## Related

- [Expand adapter differential fuzzing and close primitive fuzz coverage gaps](/quest/m4/expand-adapter-and-primitive-fuzz-coverage.md) - adds continuous differential fuzzing for adapter parsers
- [Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - settles `id-RSAES-OAEP` OID handling in `rind` core
