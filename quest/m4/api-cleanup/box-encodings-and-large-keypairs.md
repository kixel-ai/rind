# [M] Back Pkcs8 and Spki with Box<[u8]> and box large rind::KeyPair variants

## Goal

`rind::encoding::Pkcs8` and `rind::encoding::Spki` store exact-sized `Box<[u8]>` (with `Pkcs8`'s `Drop` wiping every byte of its heap slice before freeing, and `Spki` keeping `Clone`) instead of worst-case ~5 KiB / ~2.6 KiB inline stack `Buffer`s, and `rind::KeyPair` boxes its large variants (`Rsa(Box<rsa::KeyPair>)`, `MlDsa44(Box<...>)`, `MlDsa65(Box<...>)`, `MlDsa87(Box<...>)`, and all `SlhDsa*(Box<...>)`) while keeping small variants (`EcdsaP256`, `EcdsaP384`, `EcdsaP521`, `Ed25519`) inline. Stack sizes for small-key exports (`ed25519`, `ecdsa`) and `rind::KeyPair` drop from multi-KiB to a few hundred bytes, and all zeroing tests, heap-scratch checks, adapters, and Lean proofs pass.

Non-goals: boxing `rsa::Signature`, `ecdsa::Signature`, `ed25519::Signature`, `encoding::Sec1`, or changing `no_std + alloc` requirements.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ back `Pkcs8` and `Spki` with exact-sized `Box<[u8]>` and box large variants (`Rsa`, `MlDsa*`, `SlhDsa*`) in `rind::KeyPair` (rejected: only boxing `Pkcs8`/`Spki` while keeping `rind::KeyPair` variants inline; dropping the change).

- In `rind/src/high/signature.rs`:
  - Replace `Pkcs8(Buffer<MAX_PKCS8_LEN>)` with `Pkcs8(Option<Box<[u8]>>)` (or `Box<[u8]>` with `low::zeroise(&mut self.0)` in `Drop`, matching `argon2::Secret` so every byte on the heap and in the wrapper is wiped on drop and verified by `rind/tests/zeroing.rs` and `rind/tests/heap_scratch.rs`).
  - Replace `Spki(Buffer<MAX_SPKI_LEN>)` with `Spki(Box<[u8]>)`, encoding into a temporary buffer sized to the algorithm's own maximum (not global `MAX_SPKI_LEN` / `MAX_PKCS8_LEN` where smaller) and copying the written span into `Box<[u8]>`.
  - Keep `AsRef<[u8]>` and `Debug` (redacted for `Pkcs8`, byte-showing for `Spki`) unchanged.
- In `rind/src/high/signature/any.rs`:
  - Box `Rsa`, `MlDsa*`, and `SlhDsa*` variants in `rind::KeyPair` (`Rsa(Box<rsa::KeyPair>)`, `$variant(Box<$module::KeyPair<$set>>)`), drop the `#[allow(clippy::large_enum_variant)]` override if clippy is now clean, and add a `const` size assertion guarding `size_of::<rind::KeyPair>()`.
- Update callers matching on `rind::KeyPair` across the workspace (`rind-rustls`, `rind-rcgen`, `rind-jsonwebtoken`, `rind-dimpl`, `rind/tests/`, `fuzz`, `MIGRATING.md`).
- Update affected Lean proofs (`SignatureBuffer`, `MlDsaPkcs8`, `MlDsaSpki`, `RsaDispatch`, etc.) and verify with `admin/prove lean`, `admin/ctgrind`, `tests/zeroing.rs`, `tests/heap_scratch.rs`, and `just ci`.
- Mark the PR as breaking (`feat!:`) per `STABILITY.md` because `rind::KeyPair`'s public variant field types change.

## Required

- [Remove rind-openmls and the five RustCrypto trait bridges](/quest/m0/slim-down/remove-unused-adapters.md) - avoids churning removed adapters
