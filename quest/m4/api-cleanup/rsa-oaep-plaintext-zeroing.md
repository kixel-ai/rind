# [S] Wipe rind::rsa::Plaintext on drop

## Goal

Wipe `rind::rsa::Plaintext` (RSA-OAEP key-transport decryption output) on drop via `Drop` calling `low::zeroise_value(&mut self.0)`, add it to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, refresh the drop-glue proof manifest (`admin/drop-manifest --fix`), and clarify `AGENTS.md`'s wiping bullet to note that OAEP key-transport plaintexts (`rsa::Plaintext`) are wiped on drop while bulk AEAD plaintexts remain unwiped.

Non-goals: changing `rsa::KeyPair` key floors or OIDs (owned by [rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md)) or `rsa::PublicKey` component accessors (owned by [rsa-public-key-components-and-der-cleanup](/quest/m4/api-cleanup/rsa-public-key-components-and-der-cleanup.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`): ✅ wipe `rsa::Plaintext` (OAEP key transport) on drop and clarify `AGENTS.md` accordingly (rejected: keeping `rsa::Plaintext` unwiped).

Split from `rsa-hardening-and-components` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so this non-breaking zeroization improvement lands independently in parallel.

1. Implement `Drop` calling `low::zeroise_value(&mut self.0)` on `rind::rsa::Plaintext` (`rind/src/high/oaep.rs`).
2. Add `crate::rsa::Plaintext` to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, then run `admin/drop-manifest --fix` and `just prove drop-listings` if release drop code moves.
3. Update `AGENTS.md`'s wiping bullet for OAEP key-transport plaintexts (`rsa::Plaintext`).
4. Verify with `just prove lean --changed`, `rind-tests/tests/zeroing.rs`, and `just ci`.

## Hosts

- linux - Lean proof checking and drop-listing checks run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Harden rind::rsa 2048-bit key floors and id-RSAES-OAEP OID separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md) - parallel breaking RSA hardening sibling
- [Expose rsa::PublicKey component accessors and retire duplicate adapter DER parsers](/quest/m4/api-cleanup/rsa-public-key-components-and-der-cleanup.md) - parallel RSA accessor sibling
- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - parent pre-1.0 API cleanup epic
