# [M] Clean up rind's pre-1.0 public API for safety, footprint, and consistency

## Goal

After every child quest merges, verify `rind`'s pre-1.0 public API surface end-to-end: `README.md`, `docs/architecture.md`, `docs/migrating/guide.md`, `docs/platforms.md`, `docs/randomness.md`, `docs/stability.md`, and rustdoc examples match every settled change, zero stale references to removed or renamed items (`hkdf::Okm`, `rsa::PublicKey::new`, `rsa::EncryptingKey::new`, old `&'static Algorithm` APIs on `aead`/`aead::gcm`/`cipher`/`key_wrap`/`digest`/`hmac`/`hkdf`/`pbkdf2`/`ecdsa`, old `aead::Key::open_*` / `agreement::PrivateKey::agree` / `hpke::Recipient::new(&[u8])` / `digest::Context::finish` / `hmac::Context::sign` / raw `&[u8]` context `ml_dsa` and `slh_dsa` signatures, `rsa::KeyPair::prime_bits` outside `legacy`, `__ctgrind` Cargo feature, positional `argon2::Params::new`) remain anywhere in the workspace, and `just ci --all`, `admin/prove`, and `quest check` pass cleanly.

Non-goals: changing adapter upstream APIs or keeping both `&'static Algorithm` and typed symmetric APIs side by side.

## Plan

Closing verification once all children land:

- Grep the workspace (`rind/`, kept adapters, `rind-bench/`, `fuzz/`, `proofs/`, `site/`, `quest/`, and root docs) for stale references to the old signatures and removed types, fixing any leftovers.
- Confirm `docs/architecture.md` and `docs/stability.md`'s pre-1.0 checklist reflect the settled API shape and that `docs/migrating/guide.md` maps every changed item accurately.
- Run `just ci --all`, `admin/prove`, and `quest check`.

## Required

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - promoted to `m1/foundations/` so `AeadDispatch` and `QuicDispatch` retire in `m1`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - promoted to `m1/foundations/` so `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` retire in `m1`
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - promoted to `m1/foundations/` so `EcdsaDispatch` retires directly to monomorphic types without enum-dispatch churn
