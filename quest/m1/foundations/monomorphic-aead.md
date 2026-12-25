# [XL] Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey

## Goal

In one coordinated breaking `rind::aead` overhaul (folding the previously planned open-nonce, vectored-AAD, and `RandomizedNonceKey` cleanup into the monomorphic AEAD migration so callers, adapters, downstreams, and AEAD Lean proofs migrate once):

- Replace `aead::Algorithm` (`&'static Algorithm`) function-pointer dispatch with monomorphic generic types parameterized by shared AEAD marker enums (`Aes128Gcm`, `Aes192Gcm`, `Aes256Gcm`, `ChaCha20Poly1305`):
  - `aead::Key<A: Algorithm>` with infallible `Key::<A>::new(key: &A::KeyBytes)` (`&[u8; 16]`, `&[u8; 24]`, `&[u8; 32]`), shrinking `Key<ChaCha20Poly1305>` from 896 B `align(64)` to 32 B and removing indirect function-pointer calls per packet; and monomorphic `aead::gcm::Key<A: AesGcmAlgorithm>` (`new(&A::KeyBytes, TagLength)`) reusing `Aes128Gcm`, `Aes192Gcm`, and `Aes256Gcm`.
  - `aead::Sealer<'a, A: Algorithm>` carrying `#[must_use]`, with `#[must_use]` on `Sealer::finish`, `aead::Tag`, and `aead::gcm::Tag`, redacting `aead::Tag`'s `Debug` output (matching `gcm::Tag`), and linking only `A`'s sealing code automatically by monomorphization (superseding deleted `quest/m4/adoption/sealer-links-one-cipher.md`).
  - `aead::quic::HeaderProtectionKey<A>` reusing `Aes128Gcm`, `Aes256Gcm`, and `ChaCha20Poly1305` (with infallible `new(&A::KeyBytes)`), retiring `QuicDispatch.lean`.
  - Safe `InOut` room verification before sealing in `seal_in_place_append_tag` across `aead::Key<A>`, `aead::gcm::Key<A>`, and `RandomizedNonceKey` (extending `in_out` by `TAG_LEN` zeros and checking `as_mut().len()` grew by `TAG_LEN` before encrypting, matching `rind-aws-lc-rs`'s `append_tag_room`), plus an opt-in non-`Clone` `aead::NonceCounter` (`next(&mut self) -> Result<Nonce, Error>`, failing with `Error::MessageLimitReached` after `u64::MAX`, wiped on drop with `ZeroizeOnDrop`).
- `aead::Key<A>::open_in_place` and `open_in_place_separate_tag` take `nonce: &[u8; 12]` instead of `Nonce`, and `aead::gcm::Key::open_in_place` and `open_in_place_separate_tag` take `iv: &[u8]` instead of `Iv<'_>` (validating non-empty / `< 2^61` bytes with `Error::WrongLength`), reserving `assume_unique_for_key` strictly for sealing.
- `aead::Key<A>`, `aead::Sealer<'a, A>`, `aead::gcm::Key`, and `aead::RandomizedNonceKey` take vectored `aad: &[&[u8]]` (matching `hkdf::Prk::fill`), eliminating scratch allocations for split headers such as `rind-str0m/src/srtp.rs`'s SRTCP split AAD without regressing single-slice short-packet throughput.
- `aead::RandomizedNonceKey` implements `Clone`, `seal_in_place_separate_tag`, `open_in_place_separate_tag`, and `hkdf::KeyType` derivation (taking `nonce: &[u8; 24]` on `open_*` to match `aead::Key::open_*`, with `RandomNonce::as_bytes(&self) -> &[u8; 24]` and `TryFrom<&[u8]>`).
- Update `rind-rustls` to use concrete `Tls13Cipher<A>` (`Box<Tls13Cipher<ChaCha20Poly1305>>` shrinks from 960 B to ~48 B across TLS 1.3 cipher pairs, eliminating the 896 B zeroise and indirect call per record) and single-allocation `XChaCha20Ticketer::encrypt` via `RandomizedNonceKey::seal_in_place_separate_tag`.
- Retire `AeadDispatch`'s function-pointer dispatch models and `QuicDispatch.lean` (keeping only the minimal `Sealer` key-borrow shim if still needed by Aeneas) so Aeneas translates AEAD dispatch directly.

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static Algorithm` alongside `Key<A>` (one way to do each job per `AGENTS.md`), changing sealing `Nonce` / `Iv<'_>` uniqueness wrappers, changing `rind::hpke`'s public single-slice `aad: &[u8]` or runtime RFC 9180 suite descriptors (HPKE dispatches internally onto `aead::Key<A>`), adding an `Into<Aad>` wrapper trait, or changing AES-GCM's internal CPU-tier dispatch table (kept single-table per `benchmarks/aead-key-ops.md`).

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`):

- ✅ Take `&[u8; 12]` on `aead::Key::open_*` (and `&[u8]` on `gcm::Key::open_*`), finish `RandomizedNonceKey`, and mark `Sealer` `#[must_use]` (rejected: keeping `Nonce`/`Iv` on `open_*`; dropping the change).
- ✅ Take vectored `aad: &[&[u8]]` directly across `rind::aead` (rejected: `impl Into<Aad<'_>>`; separate `*_vectored` methods; dropping vectored AAD).

Amended 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Replace `&'static Algorithm` with monomorphic `aead::Key<A>`, `aead::Sealer<'a, A>`, and `aead::quic::HeaderProtectionKey<A>` using shared markers (`Aes128Gcm`, `Aes192Gcm`, `Aes256Gcm`, `ChaCha20Poly1305`) and infallible `Key::new(&A::KeyBytes)`, superseding the 2026-12-12 `&'static Algorithm` choice and deleting `quest/m4/adoption/sealer-links-one-cipher.md` (rejected: keeping `&'static Algorithm`; keeping a second typed API alongside `&'static Algorithm`; fallible slice `Key::new(&[u8]) -> Result<Self, Error>`).
- ✅ Fold `aead-nonces-aad-and-randomized-key` into this single coordinated breaking `rind::aead` quest rather than shipping two sequential breaking AEAD PRs (rejected: splitting monomorphic `Key<A>` and open-nonces/vectored-AAD/`RandomizedNonceKey` into two sequential PRs).

Amended 2026-12-25 (backlog cleanup):

- ✅ Promote this quest and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) from `m4/api-cleanup/` into `m1/foundations/` so `AeadDispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` retire directly in `m1` instead of holding `m1` TLS 1.3 `✓` rows behind `m4`.

Amended 2026-12-25 (maintainer, `/quest-plan`):

- ✅ Fold `aead::gcm::Key<A>`, `#[must_use]` on `aead::Tag`/`gcm::Tag`/`Sealer::finish`, redacted `Debug` on `aead::Tag`, `Extend` room verification before sealing in `seal_in_place_append_tag`, and opt-in `aead::NonceCounter` into this coordinated `rind::aead` overhaul (rejected: splitting into a second breaking AEAD PR; omitting `NonceCounter`).
Implementation steps:

1. **Monomorphic `aead` & `aead::quic` API (Aeneas-clean):**
   - Define uninhabited marker enums `Aes128Gcm`, `Aes192Gcm`, `Aes256Gcm`, `ChaCha20Poly1305` in `rind::aead` implementing sealed `aead::Algorithm` (`const KEY_LEN: usize`, `type KeyBytes: AsRef<[u8]>`, hidden concrete inner key and sealer types). Follow [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern: omit `UnwindSafe` / `RefUnwindSafe` supertrait bounds on the sealed trait (`AeneasVerif/aeneas#1642`), implement both explicitly on the public wrapper types with a compile-time `const` assertion and generic-caller test, and split methods into a subtrait if any method references its own impl (`AeneasVerif/aeneas#1264`).
   - `aead::Key<A>` wraps `A::Inner` directly (`Key<ChaCha20Poly1305>` = 32 B, zero `Expanded`/`Ops` fn-pointer table, zero `large_enum_variant` bloat) and wipes on drop via `zeroise_value`. Parameterize `aead::gcm::Key<A>` over `Aes128Gcm`/`Aes192Gcm`/`Aes256Gcm` with infallible `new(&A::KeyBytes, TagLength)`. Mark `aead::Sealer<'a, A>`, `Sealer::finish`, `aead::Tag`, and `aead::gcm::Tag` `#[must_use]`, and redact `aead::Tag`'s `Debug` output to match `gcm::Tag`.
   - In `seal_in_place_append_tag` across `Key<A>`, `gcm::Key<A>`, and `RandomizedNonceKey`, reserve `TAG_LEN` bytes via `in_out.extend` and verify `as_mut().len()` grew by `TAG_LEN` before sealing (returning `Error::WrongLength` without mutating plaintext on a non-growing custom `InOut`). Add opt-in `aead::NonceCounter` (`!Clone`, `!Copy`, `Drop` wipe + `ZeroizeOnDrop`) wrapping `(iv: [u8; 12], next: Option<u64>)` and returning `Error::MessageLimitReached` after `u64::MAX`.
   - Parameterize `aead::quic::HeaderProtectionKey<A: QuicAlgorithm>` over `Aes128Gcm`, `Aes256Gcm`, and `ChaCha20Poly1305` (infallible `new(&A::KeyBytes)`), deleting `Masker` and `QuicDispatch.lean`.
   - Bridge `hkdf::KeyType` cleanly into [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) (which requires this quest and ships in the same pre-1.0 breaking release): because shared uninhabited markers (`Aes128Gcm`) cannot carry two `KeyType` impls (`aead::Key` and `HeaderProtectionKey`) or be passed by value, implement `KeyType` temporarily on `core::marker::PhantomData<aead::Key<A>>`, `core::marker::PhantomData<aead::quic::HeaderProtectionKey<A>>`, and `core::marker::PhantomData<aead::RandomizedNonceKey>` while `hmac`/`hkdf` still keep `expand(info, key_type: L)` (only 3 files in `rind-tests/` call `rind::hkdf::Prk::expand`); [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) then drops the `key_type` value parameter in favor of `prk.expand::<K>(info)` implemented directly on all five output key types before release.
2. **Open nonces, vectored AAD, and `RandomizedNonceKey`:**
   - Change `Key<A>::open_*` to take `nonce: &[u8; 12]` and `gcm::Key::open_*` to take `iv: &[u8]` (calling `check_gcm_iv(iv)?` internally); update rustdoc examples so decryption never wraps nonces in `assume_unique_for_key`.
   - On `RandomizedNonceKey`: implement `Clone` under `Entry::new_secret()`, add `seal_in_place_separate_tag` and `open_in_place_separate_tag`, take `nonce: &[u8; 24]` on `open_in_place` and `open_in_place_separate_tag`, add `RandomNonce::as_bytes(&self) -> &[u8; 24]` and `TryFrom<&[u8]> for RandomNonce` returning `Error::WrongLength`.
   - Thread `aad: &[&[u8]]` through `aead.rs`, `aead/gcm.rs`, `mid/aes_gcm.rs`, `mid/gcm_sealer.rs`, `mid/chacha20poly1305.rs`, and `mid/xchacha20poly1305.rs`: validate total AAD length with checked addition against AES-GCM's `2^61 - 1` limit before modifying `in_out`, keep a zero-overhead `[] | [single]` fast path straight to the fused single-slice kernels, and feed multi-slice AAD incrementally into GHASH / Poly1305 without heap allocation.
3. **Update workspace callers and adapters:**
   - `rind-rustls`: parameterize `Tls13Cipher<A>` (`Box<Tls13Cipher<Aes128Gcm>>`, `Box<Tls13Cipher<Aes256Gcm>>`, `Box<Tls13Cipher<ChaCha20Poly1305>>`), TLS 1.2 ciphers, and QUIC header protection keys; rewrite `XChaCha20Ticketer::encrypt` to allocate one `Vec::with_capacity(16 + 24 + message.len() + 16)` using `seal_in_place_separate_tag` (and `Ordering::Relaxed` if not already landed by [rustls-kx-and-mlkem-ek-dedup](/quest/m5/speed/rustls-kx-and-mlkem-ek-dedup.md)); update `rind-rustls/tests/allocations.rs`.
   - Update `rind/src/high/hpke.rs` (internal match onto concrete `Key<A>`), `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m` (dropping `aads.concat()` at `rind-str0m/src/srtp.rs:175-183`), `rind-bench`, `fuzz`, `rind-tests`, and `docs/migrating/guide.md`.
   - Note downstream consumers (`moq`, `web-transport`, `moq.pro`, `kixel.ai`) migrate on their next `rind` version bump using `docs/migrating/guide.md`.
4. **Tests, benchmarks, and Lean proofs:**
   - Add tests covering empty `&[]`, `&[b""]`, single-slice, multi-slice AAD crossing 16-byte block boundaries, differential equivalence against concatenated AAD, `RandomizedNonceKey` clone/separate-tag/HKDF derivation/zeroing/ctgrind, `RandomNonce::try_from`, and verifying a ChaCha20-only `Sealer` fixture links no AES code (`nm --defined-only -S -C`).
   - Benchmark paired single-slice short packets (`32B`, `quic-64B`, `1350B`) and `rustls` one-record ChaCha20-Poly1305 (`64B`, `256B`) via `swole`.
   - Re-extract with Aeneas and update AEAD Lean proofs (`AesGcmApi`, `GcmKey`, `GcmSealer`, `ChaCha20Poly1305`, `ChaChaSealer`, `XChaCha20Poly1305`, `HkdfAead`, `Quic`), retiring `AeadDispatch`'s fn-pointer models and `QuicDispatch.lean` (any `HUMAN_REVIEWED_FOUNDATIONS` updates go through `@kixelated` CODEOWNERS review). Confirm that the monomorphic `aead` / `aead::quic` translations do not cross-taint ChaCha20-Poly1305 or ChaCha20 header-protection theorems with AES-GCM models (`AesGcmModel`, `GhashModel`, `Simd`, `VpaesModel`) or `xchacha`, coordinating with [decouple-clean-theorems](/quest/m1/foundations/decouple-clean-theorems.md). Verify with `admin/prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - sibling monomorphic symmetric API quest coordinating `hkdf::KeyType` and `rind-rustls` footprint
- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - sibling `m1` quest retiring asymmetric `*Dispatch.lean` hand-models
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - coordinates splitting ChaCha20-Poly1305 and QUIC header-protection translations from AES-GCM and XChaCha
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - this quest directly retires `AeadDispatch`'s fn-pointer dispatch and `QuicDispatch`
- [Deduplicate ML-KEM ek storage and shrink rind-rustls hybrid KX allocations](/quest/m5/speed/rustls-kx-and-mlkem-ek-dedup.md) - complementary non-breaking `rind-rustls` handshake allocation win
- [Route GcmSealer through the existing stitched VAES and AArch64 PMULL kernels](/quest/m5/speed/gcm-sealer-stitched-kernels.md) - speeds up `Sealer<'a, Aes*Gcm>`'s internal streaming loop
