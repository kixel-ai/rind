# [L] Monomorphic typed cipher and AES key-wrap APIs with move-only stream nonces

## Goal

Bring `rind::cipher` and `rind::key_wrap` onto the same compile-time-safe monomorphic design as `rind::aead`, `rind::digest`, and `rind::kem`, eliminating reusable stream-cipher nonces, silent partial-block keystream reuse, and KW/KWP cross-mode key mixing:

- Replace `&'static cipher::Algorithm` dispatch with shared uninhabited AES marker enums (`Aes128`, `Aes192`, `Aes256`) implementing a sealed `cipher::Algorithm` trait (`type KeyBytes: AsRef<[u8]>`, `const KEY_LEN: usize`), giving infallible `new(&A::KeyBytes)` constructors on `cipher::Aes<A>`, `cipher::AesCtr<A, const COUNTER_BITS: u8 = 32>` (validating `COUNTER_BITS` at compile time), `cipher::AesCbcEncryptingKey<A>`, `cipher::AesCbcDecryptingKey<A>`, and `key_wrap::AesKek<A, M>`.
- Replace reusable `&[u8; 16]` / `&[u8; 12]` nonce borrows on `AesCtr::apply_keystream` and `ChaCha20::apply_keystream` with move-only (`!Clone`, `!Copy`) `CtrNonce` and `ChaChaNonce` wrappers (`assume_unique_for_key`), and provide stateful `AesCtrStream<'a, A, COUNTER_BITS>` and `ChaCha20Stream<'a>` cursors (wiped on drop, `ZeroizeOnDrop`) that buffer partial-block keystream offsets and enforce counter-wrap limits so splitting a stream across non-block boundaries can never reuse keystream.
- Bind RFC 3394 KW vs RFC 5649 KWP into `key_wrap::AesKek<A, M>` via sealed mode markers (`key_wrap::Kw`, `key_wrap::Kwp`), preventing a single KEK from wrapping/unwrapping across both modes.

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static cipher::Algorithm` or `key_wrap::Mode` alongside the typed APIs (one way to do each job per `AGENTS.md`), changing `CbcIv` (already move-only), or changing `aead::gcm::Key` (covered in [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`): ✅ extend monomorphism to `cipher` and `key_wrap` with move-only `CtrNonce`/`ChaChaNonce`, stateful stream cursors, and mode-bound `AesKek<A, M>` (rejected: keeping `cipher`/`key_wrap` on `&'static Algorithm` with only nonce wrappers; skipping `cipher`/`key_wrap`).

1. **Monomorphic AES & key-wrap traits (Aeneas-clean):**
   - Define `Aes128`, `Aes192`, `Aes256` implementing sealed `cipher::Algorithm` following [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern (no `UnwindSafe`/`RefUnwindSafe` supertraits on the sealed trait; explicit impls + compile-time `const` assertions on public wrappers).
   - Parameterize `Aes<A>`, `AesCbcEncryptingKey<A>`, `AesCbcDecryptingKey<A>`, and `AesCtr<A, const COUNTER_BITS: u8 = 32>` (compile-time const assertion restricting `COUNTER_BITS` to valid AES-CTR widths such as `32`, `64`, `128`).
   - Define sealed `key_wrap::Mode` markers `Kw` and `Kwp`, making `AesKek<A, M>` take `&A::KeyBytes` infallibly and removing the runtime `Mode` parameter from `wrap_key` / `unwrap_key`.
2. **Move-only stream nonces & stateful cursors:**
   - Add `CtrNonce([u8; 16])` and `ChaChaNonce { nonce: [u8; 12], counter: u32 }` (`!Clone`, `!Copy`, `assume_unique_for_key`), consumed by one-shot `apply_keystream` and by `stream(&self, nonce) -> *Stream<'_>`.
   - Implement `AesCtrStream<'a, A, COUNTER_BITS>` and `ChaCha20Stream<'a>` (not `Clone`, wiped on drop, added to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`), tracking remaining keystream bytes in the current block and returning `Error::WrongLength` on counter overflow before mutating `inout`.
3. **Update callers, docs, and Lean proofs:**
   - Migrate `rind-aws-lc-rs/src/{cipher.rs, key_wrap.rs}`, `rind-dimpl/src/suite.rs`, `rind-str0m/src/srtp.rs`, `rind-bench`, `fuzz`, `rind-tests`, and `docs/migrating/guide.md`.
   - Re-extract with Aeneas and update AES-CTR, AES-CBC, AES-KW, and ChaCha20 Lean proofs across x86_64, aarch64, armv7, portable, and MCU; verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, paired `swole` benchmarks, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - sibling monomorphic symmetric API quest (`aead::Key<A>` and `aead::gcm::Key<A>`)
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - sibling monomorphic symmetric API quest
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - sibling monomorphic symmetric API quest
