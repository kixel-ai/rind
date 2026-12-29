# [L] Monomorphic typed HMAC, HKDF, and PBKDF2 APIs

## Goal

Replace the `&'static Algorithm` function-pointer dispatch tables on `rind::hmac`, `rind::hkdf`, and `rind::pbkdf2` with monomorphic generic types parameterized by the shared hash markers introduced by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) (`digest::{Sha256, Sha384, Sha512}` and `digest::legacy::Sha1`, re-exported strictly under `{hmac,hkdf,pbkdf2}::legacy` per `docs/architecture.md:25`):

- `hmac::Key<H>`, `hmac::Context<H>` (adding constant-time streaming `verify(self, expected: &[u8]) -> Result<(), Error>` and `verify_reset(&mut self, expected: &[u8]) -> Result<(), Error>`), `hmac::Tag<H>` (`#[must_use]`, exact-sized, redacted `Debug`, no `PartialEq`, constant-time `verify(&self, expected: &[u8])` and compile-time-bounded `verify_truncated<const N: usize>(&self, expected: &[u8; N])` enforcing `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }` so network input can never choose a short or empty prefix, wiped on drop with `ZeroizeOnDrop`), `hmac::sign::<H>(&key, data)`, and `hmac::verify::<H>(&key, data, tag)`, reusing `digest::{Sha256, Sha384, Sha512}` and `digest::legacy::Sha1` via a sealed `hmac::Algorithm: digest::Algorithm` subtrait.
- `hkdf::Salt<H>` and `hkdf::Prk<H>` reusing the same `hmac::Algorithm` markers, with `Prk::<H>::expand<K: KeyType>(&self, info: &[&[u8]]) -> K` (implemented directly on the five output key types `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>`, called as `prk.expand::<aead::Key<Aes128Gcm>>(info)` with no value argument) and `expand` / `fill` computing each block directly over `&self.0.inner` / `&self.0.outer` using concrete `H::Context` on the stack (eliminating the 576-byte `hmac::Streaming` frame, `HmacKey` clone, and 4–6 indirect calls per TLS 1.3 `HkdfLabel` while staying 100% Aeneas-translated with zero hand models).
- `pbkdf2::Secret<H>` reusing `hmac::Algorithm` markers (dropping `PBKDF2_HMAC_*` statics).
- Retire `HmacDispatch.lean` (and its `check_quote` / `HUMAN_REVIEWED_FOUNDATIONS` shim entries) and the temporary `digest::RawDigest` bridge from [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) so Aeneas translates HMAC/HKDF/PBKDF2 dispatch directly.
- Shrink `rind-rustls` handshake footprint (`Expander<H>`: 168 B → 80 B for SHA-256 across 22 allocations).

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static Algorithm` alongside the typed API (one way to do each job per `AGENTS.md`), adding new 2-way AMD/ARM HMAC key-setup assembly, changing `rind::digest` (completed by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)), or changing `rind::hpke`'s RFC 9180 runtime-negotiated suite descriptors (HPKE dispatches internally onto `hkdf::Prk<H>`).

## Plan

Split from `monomorphic-digest-hmac-hkdf` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) runs immediately in parallel with [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and unblocks [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md) directly.

Decided 2026-12-24 (maintainer, `/quest-plan`):

- ✅ Replace `&'static Algorithm` with monomorphic typed APIs across `aead`, `digest`, `hmac`, `hkdf`, and `pbkdf2` matching `rind::kem`'s marker-type pattern, plus `digest::Context::<H>::fork_finish(&self)` (rejected: keeping `&'static Algorithm` everywhere; monomorphic `aead` only; adding a crate-internal `expand_block` fn pointer to `hmac::Ops<H>` while keeping `&'static Algorithm`; adding 2-way AMD/ARM HMAC assembly).
- ✅ Reuse shared hash marker types (`Sha1`, `Sha256`, `Sha384`, `Sha512`) across `digest`, `hmac`, `hkdf`, and `pbkdf2`, and return exact-sized `Digest<H>` / `Tag<H>` wrappers (preserving redacted `Tag` `Debug` and no accidental non-CT `PartialEq`) rather than separate per-module markers or raw `[u8; N]` (rejected: separate per-module algorithm markers).

Amended 2026-12-25 (backlog cleanup):

- ✅ Promote this quest and [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) from `m4/api-cleanup/` into `m1/foundations/` so `AeadDispatch`, `QuicDispatch`, `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` retire directly in `m1` instead of holding `m1` TLS 1.3 `✓` rows behind `m4`.

Amended 2026-12-25 (maintainer, `/quest-plan`):

- ✅ Add constant-time `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (with compile-time `N >= 4 && N <= H::OUTPUT_LEN` floor), mark `Digest<H>` and `Tag<H>` `#[must_use]`, wipe `hmac::Tag<H>` on drop (`Drop` + `ZeroizeOnDrop` + `tests/zeroing.rs`), and clarify `AGENTS.md`'s wiping rule to cover PRF outputs (rejected: keeping `hmac::Tag` unwiped; omitting streaming `Context::verify`; variable-length slice `verify_prefix`).

Implementation steps:

1. **HMAC trait and wiping (`rind/src/high/hmac.rs`):**
   - Implement sealed `hmac::Algorithm: digest::Algorithm` for `Sha1`, `Sha256`, `Sha384`, `Sha512`, re-exporting `Sha256`, `Sha384`, `Sha512` at the top level of `hmac`, `hkdf`, and `pbkdf2` and re-exporting `Sha1` strictly under `hmac::legacy::Sha1`, `hkdf::legacy::Sha1`, and `pbkdf2::legacy::Sha1` (preserving the `legacy::` guard in `rind/src/lib.rs:512,567,602` and `docs/migrating/guide.md`). Follow [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern (`UnwindSafe`/`RefUnwindSafe` implemented explicitly on public wrappers with compile-time assertions).
   - Keep `hmac::Key<H>` and `hmac::Context<H>` wiping on drop (`zeroise_value`), and wipe `hmac::Tag<H>` on drop too (adding `hmac::Tag<H>` to `rind/src/zeroize_on_drop.rs` and `rind-tests/tests/zeroing.rs`, running `admin/drop-manifest --fix`, and updating `AGENTS.md`'s wiping bullet for PRF outputs). Add `hmac::Context::<H>::verify` / `verify_reset` and `hmac::Tag::<H>::verify` / `verify_truncated<const N: usize>(&self, expected: &[u8; N])` (constant-time via `constant_time::verify`, with `const { assert!(N >= 4 && N <= H::OUTPUT_LEN) }`), and mark `Tag<H>` `#[must_use]`.
   - Delete the temporary `digest::RawDigest` bridge left by [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md).
2. **Direct monomorphic HKDF-Expand (supersedes per-op `hmac::Ops` fast path):**
   - In `rind/src/high/hkdf.rs`, make `Salt<H>` wrap `hmac::Key<H>` and `Prk<H>` wrap `hmac::Key<H>`.
   - Compute each HKDF-Expand block in `Prk::<H>::expand_into` directly on a stack-local concrete `H::Context` initialized from `self.0.inner.resume()`, feeding previous block + recursive `update_parts(info)` + `[counter]`, then finishing directly through `self.0.outer.finish_with(...)` — zero `hmac::Streaming` enum, zero `HmacKey` clone, zero indirect calls, and 100% Aeneas-translatable (keeping the recursive `write_blocks` / `update_parts` structure from PR #2659).
   - Replace `hkdf::KeyType`'s value-taking `expand(info, key_type: L)` (and the temporary `PhantomData` AEAD bridge from [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md)) with `pub fn expand<K: KeyType>(&self, info: &[&[u8]]) -> K` where `KeyType: sealed::Sealed + Sized` has `const KEY_LEN: usize` and `fn from_bytes(_: Internal, bytes: &[u8]) -> Self`, implemented directly on all five output key types: `aead::Key<A>`, `aead::quic::HeaderProtectionKey<A>`, `aead::RandomizedNonceKey`, `hmac::Key<H>`, and `hkdf::Prk<H>`.
3. **PBKDF2 and internal callers (`hpke`, `signature`, `mlkem`, `mldsa`):**
   - Make `pbkdf2::Secret<H: hmac::Algorithm>` generic over `H` (`pbkdf2::Secret::<Sha256>::new(secret)`).
   - Update `rind/src/high/hpke.rs` to dispatch its RFC 9180 `Kdf` internally onto `hkdf::Salt<Sha256/384/512>` / `hkdf::Prk<...>`, keeping HPKE's public API unchanged.
   - Update `rind-rustls` (`src/hmac.rs` using `Expander<Sha256>`/`Expander<Sha384>` and TLS 1.2 `hmac::Key<H>`), plus `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-rcgen`, `rind-object-store`, `rind-bench`, `rind-tests`, `fuzz`, and `docs/migrating/guide.md`.
4. **Proofs, TCB reduction, and verification:**
   - Re-extract with Aeneas and prove `hmac`, `hkdf`, and `pbkdf2` over the translated monomorphic Rust across x86_64, aarch64, armv7, portable, and MCU; delete `HmacDispatch.lean` and drop its `check_quote` / `admin/lean_foundations.py` entries (any touched `HUMAN_REVIEWED_FOUNDATIONS` changes go through [maintainer signature review](/CONTRIBUTING.md#signed-foundations)).
   - Verify `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, `rind-rustls/tests/allocations.rs`, paired `swole` benchmarks (`hmac`, `hkdf`, `pbkdf2`, `rustls`), and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Required

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - introduces the shared `digest::Algorithm` hash markers (`Sha256`, `Sha384`, `Sha512`, `legacy::Sha1`) that `hmac::Algorithm` extends
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - makes `aead::Key<A>` and `aead::quic::HeaderProtectionKey<A>` monomorphic so `hkdf::Prk::<H>::expand<K: KeyType>(&self, info) -> K` drops its value parameter cleanly for all five output key types with zero coherence error

## Related

- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - sibling `m1` quest retiring asymmetric `*Dispatch.lean` hand-models
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - this quest directly retires `HmacDispatch`
