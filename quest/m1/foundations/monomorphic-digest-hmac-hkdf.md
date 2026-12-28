# [XL] Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs

## Goal

Replace the `&'static Algorithm` function-pointer dispatch tables on `rind::digest`, `rind::hmac`, `rind::hkdf`, and `rind::pbkdf2` with monomorphic generic types parameterized by shared hash marker types (`digest::{Sha256, Sha384, Sha512, Sha512_256, Sha3_256, Sha3_384, Sha3_512}` and `digest::legacy::{Md5, Sha1}`):

- `digest::Context<H>`, `digest::Digest<H>` (`#[must_use]`, exact-sized, no `PartialEq`, with `as_bytes(&self) -> &H::Output`), `digest::digest::<H>(data)`, and non-consuming `digest::Context::<H>::fork_finish(&self) -> Digest<H>` (preserving consuming `finish(self)` and `finish_reset(&mut self)` while eliminating `rind-rustls/src/hash.rs`'s 240-byte context clone). Preserve the `legacy` submodules per `docs/architecture.md:25`: `Md5` and `Sha1` live only under `digest::legacy`, and `Sha1` is re-exported only under `hmac::legacy`, `hkdf::legacy`, and `pbkdf2::legacy`.
- `hmac::Key<H>`, `hmac::Context<H>` (adding constant-time streaming `verify(self, expected: &[u8]) -> Result<(), Error>` and `verify_reset(&mut self, expected: &[u8]) -> Result<(), Error>`), `hmac::Tag<H>` (`#[must_use]`, exact-sized, redacted `Debug`, no `PartialEq`, constant-time `verify(&self, expected: &[u8])` and compile-time-bounded `verify_truncated<const N: usize>(&self, expected: &[u8; N])` enforcing `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }` so network input can never choose a short or empty prefix, wiped on drop with `ZeroizeOnDrop`), `hmac::sign::<H>(&key, data)`, and `hmac::verify::<H>(&key, data, tag)`, reusing `digest::{Sha256, Sha384, Sha512}` and `digest::legacy::Sha1` via a sealed `hmac::Algorithm` subtrait.
- `hkdf::Salt<H>` and `hkdf::Prk<H>` reusing the same `hmac::Algorithm` markers, with `Prk::<H>::expand<K: KeyType>(&self, info: &[&[u8]]) -> K` (implemented directly on the five output key types `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>`, called as `prk.expand::<aead::Key<Aes128Gcm>>(info)` with no value argument) and `expand` / `fill` computing each block directly over `&self.0.inner` / `&self.0.outer` using concrete `H::Context` on the stack (eliminating the 576-byte `hmac::Streaming` frame, `HmacKey` clone, and 4–6 indirect calls per TLS 1.3 `HkdfLabel` while staying 100% Aeneas-translated with zero hand models).
- `pbkdf2::Secret<H>` reusing `hmac::Algorithm` markers (dropping `PBKDF2_HMAC_*` statics).
- Retire the `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` function-pointer/`'static`-reference Lean hand-model files (and their `check_quote` / `HUMAN_REVIEWED_FOUNDATIONS` shim entries) so Aeneas translates the Rust dispatch directly.
- Shrink `rind-rustls` handshake footprint (`Expander<H>`: 168 B → 80 B for SHA-256 across 22 allocations; `hash::Context<H>`: 240 B → 112 B, zero 240 B `fork_finish` clone).

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static Algorithm` alongside the typed API (one way to do each job per `AGENTS.md`), adding new 2-way AMD/ARM HMAC key-setup assembly, or changing `rind::hpke`'s RFC 9180 runtime-negotiated suite descriptors (HPKE dispatches internally onto `hkdf::Prk<H>`).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Replace `&'static Algorithm` with monomorphic typed APIs across `aead`, `digest`, `hmac`, `hkdf`, and `pbkdf2` matching `rind::kem`'s marker-type pattern, plus `digest::Context::<H>::fork_finish(&self)` (rejected: keeping `&'static Algorithm` everywhere; monomorphic `aead` only; adding a crate-internal `expand_block` fn pointer to `hmac::Ops<H>` while keeping `&'static Algorithm`; adding 2-way AMD/ARM HMAC assembly).
- ✅ Reuse shared hash marker types (`Sha1`, `Sha256`, `Sha384`, `Sha512`) across `digest`, `hmac`, `hkdf`, and `pbkdf2`, and return exact-sized `Digest<H>` / `Tag<H>` wrappers (preserving redacted `Tag` `Debug` and no accidental non-CT `PartialEq`) rather than separate per-module markers or raw `[u8; N]` (rejected: separate per-module algorithm markers).

Amended 2026-12-25 (backlog cleanup):

- ✅ Promote this quest and [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) from `m4/api-cleanup/` into `m1/foundations/` so `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` retire directly in `m1` instead of holding `m1` TLS 1.3 `✓` rows behind `m4`.

Amended 2026-12-25 (maintainer, `/quest-plan`):

- ✅ Add constant-time `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (with compile-time `N >= 4 && N <= H::OUTPUT_LEN` floor), mark `Digest<H>` and `Tag<H>` `#[must_use]`, wipe `hmac::Tag<H>` on drop (`Drop` + `ZeroizeOnDrop` + `tests/zeroing.rs`), and clarify `AGENTS.md`'s wiping rule to cover PRF outputs (rejected: keeping `hmac::Tag` unwiped; omitting streaming `Context::verify`; variable-length slice `verify_prefix`).
Implementation steps:

1. **Trait and marker design (Aeneas-clean):**
   - Define uninhabited marker enums `Sha256`, `Sha384`, `Sha512`, `Sha512_256`, `Sha3_256`, `Sha3_384`, `Sha3_512` (re-exported in `rind::digest`) and `Md5`, `Sha1` (re-exported strictly under `rind::digest::legacy`, matching `docs/architecture.md:25` and `rind/src/lib.rs:481`) implementing a sealed `digest::Algorithm` trait (`const OUTPUT_LEN: usize`, `type Output: AsRef<[u8]> + Copy`, hidden inner context/ops). Follow [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern: omit `UnwindSafe` / `RefUnwindSafe` supertrait bounds on the sealed trait (`AeneasVerif/aeneas#1642`), implement both explicitly on the public wrapper types with a compile-time `const` assertion and generic-caller test, and split methods into a subtrait if any method references its own impl (`AeneasVerif/aeneas#1264`).
   - Expose `digest::Context::<H>::fork_finish(&self) -> Digest<H>` directly over `State::finish(&self)` (avoiding the 240-byte clone in `rind-rustls/src/hash.rs`). Preserve the 16-byte alignment layout invariant tested in `digest::tests::layout`.
   - Implement sealed `hmac::Algorithm: digest::Algorithm` for `Sha1`, `Sha256`, `Sha384`, `Sha512`, re-exporting `Sha256`, `Sha384`, `Sha512` at the top level of `hmac`, `hkdf`, and `pbkdf2` and re-exporting `Sha1` strictly under `hmac::legacy::Sha1`, `hkdf::legacy::Sha1`, and `pbkdf2::legacy::Sha1` (preserving the `legacy::` guard in `rind/src/lib.rs:512,567,602` and `docs/migrating/guide.md`).
   - Keep `hmac::Key<H>` and `hmac::Context<H>` wiping on drop (`zeroise_value`), and wipe `hmac::Tag<H>` on drop too (adding `hmac::Tag<H>` to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, running `admin/drop-manifest --fix`, and updating `AGENTS.md`'s wiping bullet for PRF outputs). Add `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (constant-time via `constant_time::verify`, with `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }` so caller protocols fix the truncated width at compile time), and mark `Digest<H>` and `Tag<H>` `#[must_use]`.
2. **Direct monomorphic HKDF-Expand (supersedes per-op `hmac::Ops` fast path):**
   - In `rind/src/high/hkdf.rs`, make `Salt<H>` wrap `hmac::Key<H>` and `Prk<H>` wrap `hmac::Key<H>`.
   - Compute each HKDF-Expand block in `Prk::<H>::expand_into` directly on a stack-local concrete `H::Context` initialized from `self.0.inner.resume()`, feeding previous block + recursive `update_parts(info)` + `[counter]`, then finishing directly through `self.0.outer.finish_with(...)` — zero `hmac::Streaming` enum, zero `HmacKey` clone, zero indirect calls, and 100% Aeneas-translatable (keeping the recursive `write_blocks` / `update_parts` structure from PR #2659).
   - Replace `hkdf::KeyType`'s value-taking `expand(info, key_type: L)` (and the temporary `PhantomData` AEAD bridge from [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md)) with `pub fn expand<K: KeyType>(&self, info: &[&[u8]]) -> K` where `KeyType: sealed::Sealed + Sized` has `const KEY_LEN: usize` and `fn from_bytes(_: Internal, bytes: &[u8]) -> Self`, implemented directly on all five output key types: `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>` (called as `prk.expand::<aead::Key<Aes128Gcm>>(info)`, `prk.expand::<hmac::Key<Sha256>>(info)`, etc. — zero coherence conflicts on shared uninhabited markers).
3. **PBKDF2 and internal callers (`hpke`, `signature`, `mlkem`, `mldsa`):**
   - Make `pbkdf2::Secret<H: hmac::Algorithm>` generic over `H` (`pbkdf2::Secret::<Sha256>::new(secret)`).
   - Update `rind/src/high/hpke.rs` to dispatch its RFC 9180 `Kdf` internally onto `hkdf::Salt<Sha256/384/512>` / `hkdf::Prk<...>`, keeping HPKE's public API unchanged.
   - Update `rind-rustls` (`src/hash.rs` using `Context<Sha256>`/`Context<Sha384>` and `fork_finish(&self)`, `src/hmac.rs` using `Expander<Sha256>`/`Expander<Sha384>` and TLS 1.2 `hmac::Key<H>`), plus `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-openmls`, `rind-object-store`, `rind-openssl`, `rind-bench`, `rind-tests`, `fuzz`, and `docs/migrating/guide.md`.
   - Note downstream consumers (`moq`, `web-transport`, `moq.pro`, `kixel.ai`) will migrate on their next `rind` version bump using `docs/migrating/guide.md`.
4. **Proofs, TCB reduction, and verification:**
   - Re-extract with Aeneas and prove `digest`, `hmac`, `hkdf`, and `pbkdf2` over the translated monomorphic Rust across x86_64, aarch64, armv7, portable, and MCU; delete `DigestDispatch.lean`, `DigestAlgorithm.lean`, and `HmacDispatch.lean` and drop their `check_quote` / `admin/lean_foundations.py` entries (any touched `HUMAN_REVIEWED_FOUNDATIONS` changes go through [maintainer signature review](/CONTRIBUTING.md#signed-foundations)).
   - Verify `admin/prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, `rind-rustls/tests/allocations.rs`, paired `swole` benchmarks (`digest`, `hmac`, `hkdf`, `pbkdf2`, `rustls`), and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - makes `aead::Key<A>` and `aead::quic::HeaderProtectionKey<A>` monomorphic so `hkdf::Prk::<H>::expand<K: KeyType>(&self, info) -> K` drops its value parameter cleanly for all five output key types with zero coherence error

## Related

- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - sibling `m1` quest retiring asymmetric `*Dispatch.lean` hand-models
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - this quest directly retires `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch`
- [Hold an ML-KEM key pair's encapsulation key once](/quest/m5/speed/rustls-kx-and-mlkem-ek-dedup.md) - complementary non-breaking memory win for `rind-rustls` handshakes
