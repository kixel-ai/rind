# [S] Expose rsa::PublicKey component accessors and retire duplicate adapter DER parsers

## Goal

Expose `rsa::PublicKey::modulus(&self) -> &[u8]` and `rsa::PublicKey::exponent(&self) -> &[u8]` (big-endian unsigned integers without leading zeros, `O(1)` and allocation-free) and retire the duplicate PKCS#1 DER parsers across three adapters: drop `pkcs1 = "0.8"` from `rind-jsonwebtoken`, remove PKCS#1 component parsing from `rind-ring/src/rsa.rs` and `rind-aws-lc-rs/src/der.rs`, and make `rind-aws-lc-rs`'s `untrusted` dependency optional behind `ring-io` and `ring-sig-verify` (matching upstream `aws-lc-rs`).

Non-goals: breaking `rsa::KeyPair` key-floor or `id-RSAES-OAEP` OID changes (owned by [rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md)) or `rsa::Plaintext` drop zeroing (owned by [rsa-oaep-plaintext-zeroing](/quest/m4/api-cleanup/rsa-oaep-plaintext-zeroing.md)).

## Plan

Split from `rsa-hardening-and-components` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so this non-breaking additive API and adapter dependency cleanup lands independently in parallel.

1. **Public key component accessors (`rind/src/high/signature/rsa.rs`):**
   - Expose `rsa::PublicKey::modulus(&self) -> &[u8]` and `exponent(&self) -> &[u8]` (storing stripped big-endian slices or offsets alongside the cached PKCS#1 encoding so access is `O(1)` and allocation-free).
2. **Adapter DER cleanup (`rind-jsonwebtoken`, `rind-ring`, `rind-aws-lc-rs`):**
   - Remove `pkcs1 = "0.8"` from `rind-jsonwebtoken/Cargo.toml` and replace `rind-jsonwebtoken/src/lib.rs`'s DER re-parse with `public_key.modulus()` / `public_key.exponent()`.
   - Remove PKCS#1 component parsing from `rind-ring/src/rsa.rs` and `rind-aws-lc-rs/src/der.rs` (replacing the remaining 15-line `der::is_spki` check with a direct slice check), and make `untrusted` optional in `rind-aws-lc-rs/Cargo.toml` (`ring-io = ["dep:untrusted", "alloc"]`, `ring-sig-verify = ["dep:untrusted"]`).
3. **Validation:**
   - Update RSA Lean proofs if `PublicKey`'s layout changes, and verify with `just prove lean --changed`, `admin/adapter-api`, `sh/powerset.sh` (for `rind-aws-lc-rs` without `ring-io`/`ring-sig-verify`), and `just ci`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - parallel breaking RSA hardening sibling
- [Wipe rind::rsa::Plaintext on drop](/quest/m4/api-cleanup/rsa-oaep-plaintext-zeroing.md) - parallel OAEP zeroing sibling
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - parent pre-1.0 API cleanup epic
