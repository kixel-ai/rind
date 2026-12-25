# [M] Fix adapter heap-zeroing leak, scatter copy, KeyRejected descriptions, and ring Arc

## Goal

Fix four concrete zeroing, allocation, and upstream-parity bugs across `rind-aws-lc-rs` and `rind-ring` without altering any upstream adapter API signature:

1. **`rind-aws-lc-rs` heap secret leak:** `PqdsaKeyPair::from_raw_private_key` wipes its temporary heap PKCS#8 `Vec<u8>` via `Wiped<Vec<u8>>` before freeing (enforced by a regression test in `rind-aws-lc-rs/tests/zeroing.rs`).
2. **`rind-aws-lc-rs` zero-allocation scattered AEAD sealing:** `LessSafeKey::seal_in_place_scatter` (and `TlsRecordSealingKey::seal_out_of_place_scatter`) seals `in_out` and `extra_in` directly via `rind::aead::Sealer` instead of allocating and copying plaintext into an unwiped heap `Vec<u8>`.
3. **`rind-aws-lc-rs` `KeyRejected::description_()` parity:** map `rind::KeyRejected` variants to the exact reason strings `aws-lc-rs` defines (`"InconsistentComponents"`, `"InvalidEncoding"`, `"TooSmall"`, `"TooLarge"`, `"WrongAlgorithm"`, `"UnexpectedError"`, `"Unspecified"`) — verified differentially against `aws-lc-rs` for each rejected input — rather than collapsing every rind error to `"InvalidEncoding"`.
4. **`rind-ring` zero-allocation AEAD key wrapper:** drop the redundant `Arc<rind::aead::Key>` inside `rind_ring::aead::LessSafeKey` (`rind::aead::Key` already implements `Clone`), eliminating a heap allocation on every `UnboundKey::new`.

Non-goals: adding non-upstream public items to adapters, altering `rind-rcgen::KeyPair::zeroize()` (which matches upstream `rcgen 0.14`'s `serialized_der`-only wipe so `KeyPair` stays usable and `der_bytes(&self) -> &[u8]` stays sound, while `rind`'s inner key already wipes itself on drop), touching `rind-dimpl` panics mandated by upstream `dimpl`'s infallible trait signatures, or changing `rind-ring`'s `#[cfg(feature = "std")] impl std::error::Error` (which matches `ring 0.17.14`).

## Plan

- **`rind-aws-lc-rs/src/pqdsa.rs`**: change `expanded_pkcs8(id, raw_private_key)` to return `Wiped<Vec<u8>>` (matching `rind-aws-lc-rs/src/agreement/engine.rs`) so an unwiped heap PKCS#8 buffer cannot be dropped on either `Ok` or `Err`. Add a `pqdsa_from_raw_private_key` zeroing test in `rind-aws-lc-rs/tests/zeroing.rs` using `freed::leaks`.
- **`rind-aws-lc-rs/src/aead.rs`**: in `LessSafeKey::seal_in_place_scatter`, replace the `Vec::new()` join-and-copy path (which carries a stale comment from before `rind::aead::Sealer` existed) with `Sealer::new(&self.key, nonce.into_rind(), aad.as_ref())`, `sealer.update(in_out)`, `extra_out.copy_from_slice(extra_in); sealer.update(extra_out)`, and `tag_out.copy_from_slice(sealer.finish().as_ref())`. Verify differential parity against `aws-lc-rs` for empty, single-byte (TLS 1.3 content type), and multi-block `extra_in` inputs.
- **`rind-aws-lc-rs/src/error.rs`**: map `rind::KeyRejected`'s underlying reasons strictly to `aws-lc-rs`'s seven `description_()` names (`InconsistentComponents`, `InvalidEncoding`, `TooSmall`, `TooLarge`, `WrongAlgorithm`, `UnexpectedError`, `Unspecified`), adding differential tests asserting `ours.description_() == theirs.description_()` against `aws-lc-rs` for every mapped malformed-key case.
- **`rind-ring/src/aead.rs`**: store `rind::aead::Key` directly in `LessSafeKey` (deriving `Clone`), removing `Arc::new` from `UnboundKey::new`.
- Run `just ci`, `admin/adapter-api`, `rind-aws-lc-rs` & `rind-ring` zeroing tests, and `admin/ctgrind` on the affected adapters.

## Related

- [Adapter drop-zeroing and CT/platform doc sync](/quest/m2/adapter-zeroing-and-ct-doc-sync.md) - covers copied public-key drop wipes in `rind-ring` and `rind-aws-lc-rs` ([PR #2782](https://github.com/kixel-ai/rind/pull/2782))
