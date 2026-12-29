# [M] Return a #[must_use] PlaintextSlice from length-shrinking in-place decrypt and unwrap APIs

## Goal

Make silently discarding the shortened plaintext slice from in-place decryption and padded key unwrapping a compile-time `unused_must_use` warning/error rather than a silent trailing-tag or trailing-padding bug:

- Today, every length-shrinking in-place decrypt/unwrap API in `rind` returns `Result<&'a mut [u8], Error>`. Writing `key.open_in_place(nonce, aad, &mut buf)?;` (or `.unwrap();`, as `rind-tests/tests/zeroing.rs:370` currently does) consumes `Result` and silently drops the shortened slice with zero compiler warnings even under `#![forbid(unused_must_use)]`, leaving 16 tag bytes, 1–16 PKCS#7 padding bytes, or 0–7 AES-KWP padding bytes attached to `buf`. `rind/src/aead.rs` and `rind/src/aead/gcm.rs` currently rely on prose warnings alone.
- Introduce a zero-cost, `#[repr(transparent)]`, `#[must_use]` borrowed wrapper `rind::PlaintextSlice<'a>(&'a mut [u8])` implementing `Deref<Target = [u8]>`, `DerefMut`, `AsRef<[u8]>`, `AsMut<[u8]>`, `into_slice(self) -> &'a mut [u8]`, slice/array `PartialEq` impls, and redacted `Debug` (`PlaintextSlice { len: N, .. }`, preventing accidental logging of decrypted plaintext or unwrapped keys), with no `Drop` impl (`no_std`, zero allocation, zero drop-glue overhead).
- Return `Result<PlaintextSlice<'a>, Error>` from every length-shrinking in-place decrypt/unwrap API:
  - `aead::Key::<A>::open_in_place`
  - `aead::gcm::Key::<A>::open_in_place`
  - `aead::RandomizedNonceKey::open_in_place`
  - `hpke::Recipient::open_in_place`
  - `cipher::AesCbcDecryptingKey::<A>::decrypt`
  - `key_wrap::AesKek::<A, M>::unwrap_key` (or `Kwp` if `Kw` and `Kwp` expose distinct methods, keeping `unwrap_key` uniform)
- Leave non-shrinking methods (`*_open_in_place_separate_tag`, `AesCbcDecryptingKey::decrypt_blocks`) returning `Result<&'a mut [u8], Error>`, since their input buffer already has the exact plaintext length.

All workspace callers, adapters, tests, rustdoc examples, `docs/migrating/guide.md`, and Aeneas/Lean proofs pass with zero hand models added.

Non-goals: replacing `&mut [u8]` with a `Vec`-only or `Truncate`-trait buffer API (breaks stack-slice `no_std` callers and adapters), adding duplicate `open_in_place_vec` methods alongside `open_in_place` (one way to do each job per `AGENTS.md`), wiping AEAD/CBC plaintexts on drop (`AGENTS.md` keeps bulk plaintexts unwiped), or changing adapter upstream APIs (`rind-ring`, `rind-aws-lc-rs`, `rind-rustls`, etc. convert via `.into_slice()` or `.len()`).

## Plan

Decided 2026-12-29 (afk, /quest-afk):
- ✅ Return a single shared crate-root `#[must_use]` borrowed `rind::PlaintextSlice<'a>` (`#[repr(transparent)]`, `Deref<Target = [u8]>`, `DerefMut`, `into_slice`, redacted `Debug`) from all six length-shrinking decrypt/unwrap methods while keeping non-shrinking `*_separate_tag` and `decrypt_blocks` on `&'a mut [u8]` — catches `key.open_in_place(..., &mut buf)?;` at compile time, stays 100% `no_std` and zero-allocation, works seamlessly with existing `.len()` / `&*pt` / `assert_eq!(pt, b"...")` call sites, avoids four per-module wrapper types, and stays distinct from owned/wiped `rsa::Plaintext` (rejected: a `Truncate` buffer trait that breaks `&mut [u8]` callers or duplicates methods; returning a `#[must_use]` `PlaintextLen(usize)` that forces manual re-slicing; doc-only warning).
- ✅ Gate on [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-cipher-and-key-wrap](/quest/m4/api-cleanup/monomorphic-cipher-and-key-wrap.md) so AEAD, CBC, and KWP Lean proofs migrate once onto their final monomorphic signatures rather than rebasing in-flight PR `#2970` and redoing proof extraction twice (rejected: landing before monomorphization and churning AEAD/CBC/KWP proofs twice).

Implementation steps:

1. **Aeneas feasibility spike & `PlaintextSlice<'a>` definition (`rind/src/lib.rs`):**
   - Define `#[must_use = "the input buffer keeps the trailing tag or padding; use this slice or truncate the buffer to its length"] #[repr(transparent)] pub struct PlaintextSlice<'a>(&'a mut [u8]);` (with `into_slice(self) -> &'a mut [u8]`, `Deref<Target = [u8]>`, `DerefMut`, `AsRef<[u8]>`, `AsMut<[u8]>`, redacted `fmt::Debug`, and `PartialEq<[u8]>` / `PartialEq<&[u8]>` / `PartialEq<[u8; N]>` / `PartialEq<&[u8; N]>`).
   - Construct `Ok(PlaintextSlice(slice))` via explicit `match` (never `.map(PlaintextSlice)`, per `UPSTREAM.md`'s Aeneas rule) and verify Charon/Aeneas extraction on `aead::Key::open_in_place`, `AesCbcDecryptingKey::decrypt`, and `AesKek::unwrap_key` first. Never add a hand model for `PlaintextSlice` (`AGENTS.md`): if Aeneas hits an extraction quirk on a mutable-borrow newtype in `mid`, keep internal helpers returning `Result<&'a mut [u8], Error>` and verify the thin public wrapper translates cleanly.
2. **Update the six length-shrinking methods & callers:**
   - Switch `aead::Key::open_in_place`, `aead::gcm::Key::open_in_place`, `aead::RandomizedNonceKey::open_in_place`, `hpke::Recipient::open_in_place`, `cipher::AesCbcDecryptingKey::decrypt`, and `key_wrap::AesKek::unwrap_key` to return `Result<PlaintextSlice<'a>, Error>`.
   - Update adapters (`rind-ring/src/aead.rs`, `rind-aws-lc-rs/src/{aead.rs, cipher.rs, key_wrap.rs}` using `.into_slice()`, `rind-rustls/src/{aead.rs, quic.rs, hpke.rs, ticketer.rs}`, `rind-dimpl/src/suite.rs`, `rind-str0m/src/srtp.rs`), tests (fixing `rind-tests/tests/zeroing.rs:370` and updating `rind/src/test/{binsec,qemu}.rs`), `rind-bench/`, `fuzz/`, rustdoc examples, and `docs/migrating/guide.md`.
   - Add a `compile_fail` doctest with `#![deny(unused_must_use)]` proving `key.open_in_place(nonce, aad, &mut buf)?;` fails to compile when the returned `PlaintextSlice` is discarded, plus a test confirming `Debug` redacts plaintext bytes.
3. **Proofs & validation:**
   - Re-extract with Aeneas and update AEAD, GCM, XChaCha20-Poly1305, HPKE, AES-CBC, and AES-KWP Lean proofs; verify with `just prove lean --changed`, `admin/ctgrind`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - settles `aead::Key<A>`, `aead::gcm::Key<A>`, and `RandomizedNonceKey` signatures before changing `open_in_place`'s return type
- [Monomorphic typed cipher and AES key-wrap APIs with move-only stream nonces](/quest/m4/api-cleanup/monomorphic-cipher-and-key-wrap.md) - settles `AesCbcDecryptingKey<A>` and `AesKek<A, M>` signatures before changing `decrypt` and `unwrap_key`'s return types

## Related

- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - sibling `#[must_use]` and HPKE cleanup
- [Type RSA-OAEP labels with OaepLabel<'a> and close remaining #[must_use] gaps](/quest/m4/api-cleanup/oaep-typed-label-and-must-use.md) - sibling `#[must_use]` cleanup
