# [L] Harden rind::rsa key floors, OID separation, component accessors, and OAEP plaintext zeroing

## Goal

Tighten `rind::rsa`'s misuse resistance, remove `rind-ring`'s legacy quirks from the main `rsa` surface, retire duplicate PKCS#1 DER parsers across three adapters, and wipe RSA-OAEP decrypted key-transport outputs:

- Enforce a `>= 2048`-bit modulus floor directly in `rind::rsa::KeyPair` constructors (`from_pkcs8`, `from_pkcs1`, `from_components`), moving `rind-ring`'s 2047-bit compatibility (`prime_bits()`, `VerificationAlgorithm::floor_in_bytes()`, and a 2047-bit loader) behind `rind::rsa::legacy` so direct callers and the five other adapters get `>= 2048` bits by construction without manual `modulus_bits() < 2048` checks.
- Reject `id-RSAES-OAEP` PKCS#8 and SPKI OIDs on `rind::rsa::KeyPair` and `rind::rsa::PublicKey`, accepting `id-RSAES-OAEP` only in `rsa::DecryptingKey` and `rsa::EncryptingKey` so encryption-only keys cannot silently sign or verify in `rind` core (while providing a `rind::rsa::legacy` compatibility loader solely for `rind-aws-lc-rs` to preserve `aws-lc-rs`'s permissive OID parity per `.claude/rules/adapters.md`; `rind-ring` uses only the 2047-bit `rsaEncryption` loader, matching `ring 0.17.14` which rejects `id-RSAES-OAEP`).
- Expose `rsa::PublicKey::modulus(&self) -> &[u8]` and `rsa::PublicKey::exponent(&self) -> &[u8]` (big-endian unsigned integers without leading zeros), retiring the duplicate PKCS#1 DER parsers in `rind-jsonwebtoken` (dropping its `pkcs1` dependency), `rind-ring`, and `rind-aws-lc-rs` (making `rind-aws-lc-rs`'s `untrusted` dependency optional behind `ring-io` and `ring-sig-verify`, matching upstream `aws-lc-rs`).
- Wipe `rsa::Plaintext` (OAEP decryption output) on drop with `Drop` + `ZeroizeOnDrop` (`rind/src/zeroize_on_drop.rs` + `rind-tests/tests/zeroing.rs`), and clarify `AGENTS.md`'s wiping rule to include OAEP key-transport plaintexts.

All workspace callers, adapters, tests, `docs/migrating/guide.md`, and RSA/OAEP Lean proofs pass.

Non-goals: weakening `rind::rsa`'s default `KeyPair` / `PublicKey` loaders to accept `id-RSAES-OAEP` or 2047-bit moduli, introducing an upstream divergence in `rind-aws-lc-rs`, or removing 1024-bit legacy RSA verification under `rsa::verify::legacy`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`):
- ✅ Enforce `>= 2048` bits in `rind::rsa::KeyPair` (moving 2047-bit `rind-ring` compat under `rind::rsa::legacy`) AND reject `id-RSAES-OAEP` on signing/verifying keys (rejected: keeping `id-RSAES-OAEP` accepted on signing keys for aws-lc-rs parity; keeping 2047-bit keys on `rsa::KeyPair`).
- ✅ Wipe `rsa::Plaintext` (OAEP key transport) on drop and clarify `AGENTS.md` accordingly (rejected: keeping `rsa::Plaintext` unwiped).

Implementation steps:

1. **OID separation & 2048-bit floor (`rind/src/high/{rsa.rs, signature/rsa.rs, oaep.rs}`):**
   - Split `key_algorithms!()` into signing/general OIDs (`rsaEncryption`, `id-ea-rsa`) for `rsa::KeyPair` / `rsa::PublicKey` and encryption OIDs (`rsaEncryption`, `id-RSAES-OAEP`, `id-ea-rsa`) for `rsa::DecryptingKey` / `rsa::EncryptingKey`.
   - Enforce `modulus_len_bits() >= 2048` inside `rsa::KeyPair::new`, moving 2047-bit loading (`rsaEncryption` only, matching `ring 0.17.14`), `prime_bits()`, and `VerificationAlgorithm::floor_in_bytes()` into `rind::rsa::legacy` for `rind-ring`, and exposing a separate `rind::rsa::legacy` permissive `id-RSAES-OAEP` PKCS#8/SPKI loader used solely by `rind-aws-lc-rs` (so both adapters match their respective upstreams strictly per `.claude/rules/adapters.md`). Delete redundant `modulus_bits() < 2048` checks in `rind-rustls`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-object-store`, and `rind-aws-lc-rs`.
   - Document the `id-RSAES-OAEP` signing rejection in `rind`'s rustdoc and `docs/migrating/guide.md`, and add unit tests verifying both strict rejection on `rind::rsa::{KeyPair, PublicKey}` and upstream parity on `rind-aws-lc-rs`.
2. **Public key component accessors & adapter DER cleanup:**
   - Expose `rsa::PublicKey::modulus(&self) -> &[u8]` and `exponent(&self) -> &[u8]` (storing stripped big-endian slices or offsets alongside the cached PKCS#1 encoding so access is `O(1)` and allocation-free).
   - Remove `pkcs1 = "0.8"` from `rind-jsonwebtoken/Cargo.toml` and replace `rind-jsonwebtoken/src/lib.rs`'s DER re-parse with `public_key.modulus()` / `public_key.exponent()`.
   - Remove PKCS#1 component parsing from `rind-ring/src/rsa.rs` and `rind-aws-lc-rs/src/der.rs` (replacing the remaining 15-line `der::is_spki` check with a direct slice check), and make `untrusted` optional in `rind-aws-lc-rs/Cargo.toml` (`ring-io = ["dep:untrusted", "alloc"]`, `ring-sig-verify = ["dep:untrusted"]`).
3. **OAEP `Plaintext` zeroization:**
   - Implement `Drop` calling `low::zeroise_value(&mut self.0)` on `rind::rsa::Plaintext`, add `crate::rsa::Plaintext` to `rind/src/zeroize_on_drop.rs`, `admin/drop-glue.rs`, and `rind-tests/tests/zeroing.rs`.
   - Update `AGENTS.md`'s wiping bullet to note that OAEP key-transport plaintexts (`rsa::Plaintext`) and PRF outputs (`hmac::Tag`) are wiped on drop while bulk AEAD plaintexts remain unwiped.
4. **Proofs & validation:**
   - Re-extract with Aeneas and update RSA / OAEP Lean proofs (`Rsa`, `RsaOaepApi`, `RsaOaepLoad`, `Der/Keys`) across x86_64, aarch64, armv7, and portable; verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, `admin/adapter-api`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
- [Trim published adapter dependencies across rind adapters](/quest/m4/trim-published-adapter-deps.md) - defers `rind-jsonwebtoken`'s `pkcs1` removal here so no throwaway DER reader is written
