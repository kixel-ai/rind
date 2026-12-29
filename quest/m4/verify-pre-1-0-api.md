# [M] Verify rind's pre-1.0 public API surface end-to-end

## Goal

After every pre-1.0 API cleanup quest in [api-cleanup](/quest/m4/api-cleanup/README.md) and the four promoted monomorphic quests in `m1/foundations/` merge, verify `rind`'s pre-1.0 public API surface end-to-end: `README.md`, `docs/architecture.md`, `docs/migrating/guide.md`, `docs/platforms.md`, `docs/randomness.md`, `docs/stability.md`, and rustdoc examples match every settled change, zero stale references to removed or renamed items (`hkdf::Okm`, `hkdf::Prk::new`, `kem::Message`, `rsa::PublicKey::new`, `rsa::EncryptingKey::new`, old `&'static Algorithm` APIs on `aead`/`aead::gcm`/`agreement`/`cipher`/`key_wrap`/`digest`/`hmac`/`hkdf`/`pbkdf2`/`ecdsa`, old `aead::Key::open_*` / `agreement::PrivateKey::agree(&[u8])` / `hpke::Recipient::new(&[u8])` / `digest::Context::finish` / `hmac::Context::sign` / raw `&[u8]` context `ml_dsa` or raw `&[u8]` label `rsa` OAEP signatures, `rsa::KeyPair::prime_bits` or `rsa::verify::PSS_*_ANY_SALT` outside `legacy`, `__ctgrind` Cargo feature) remain anywhere in the workspace, and `just ci --all`, `admin/prove`, and `quest check` pass cleanly.

Non-goals: changing adapter upstream APIs or keeping both `&'static Algorithm` and typed symmetric APIs side by side.

## Plan

Moved out of `quest/m4/api-cleanup/README.md` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so its `## Required` links on the promoted `m1/foundations/` quests gate only this closing sweep rather than accidentally gating every independent child inside `quest/m4/api-cleanup/`.

Closing verification once all required quests land:

- Grep the workspace (`rind/`, kept adapters, `rind-bench/`, `fuzz/`, `proofs/`, `site/`, `quest/`, and root docs) for stale references to the old signatures and removed types, fixing any leftovers.
- Confirm `docs/architecture.md` and `docs/stability.md`'s pre-1.0 checklist reflect the settled API shape and that `docs/migrating/guide.md` maps every changed item accurately.
- Run `just ci --all`, `admin/prove`, and `quest check`.

## Required

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - waits for every child quest in `quest/m4/api-cleanup/`
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - promoted to `m1/foundations/` so `AeadDispatch` and `QuicDispatch` retire in `m1`
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - promoted to `m1/foundations/` so `DigestDispatch` and `DigestAlgorithm` retire in `m1`
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - promoted to `m1/foundations/` so `HmacDispatch` retires in `m1`
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - promoted to `m1/foundations/` so `EcdsaDispatch` retires directly to monomorphic types without enum-dispatch churn
