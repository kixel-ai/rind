# [M] Type ml_dsa and slh_dsa context strings with Context<'a>

## Goal

Make `(context, message)` argument swaps on `ml_dsa` (and `slh_dsa`, if still present) a compile-time type error and unify context-length validation across signing and verification:

- Add a typed `Context<'a>(&'a [u8])` (`Context::EMPTY`, `Context::new(&'a [u8]) -> Result<Self, Error>` rejecting contexts over 255 bytes with `Error::WrongLength`, plus `as_bytes(&self) -> &'a [u8]`, `AsRef<[u8]>`, `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq`).
- Update `ml_dsa::KeyPair::{sign, signer}` and `ml_dsa::PublicKey::{verify, verifier}` (and `slh_dsa::KeyPair::sign` / `PublicKey::verify` if not yet removed by [PR #2739](https://github.com/kixel-ai/rind/pull/2739)) to take `Context<'_>` instead of raw `context: &[u8]`, eliminating both the silent swap bug (where swapping `(message, b"")` compiles and signs an empty message whenever `message.len() <= 255`) and the inconsistent `Error::WrongLength` (sign/verifier) vs `Error::BadSignature` (verify) behavior.
- Update all workspace callers, adapters, rustdoc examples, `docs/migrating/guide.md`, and ML-DSA / SLH-DSA Lean proofs.

Non-goals: keeping raw `&[u8]` context overloads alongside `Context<'_>` (one way to do each job per `AGENTS.md`), adding PreHash ML-DSA/SLH-DSA modes, or changing `rind-aws-lc-rs`'s upstream `PqdsaKeyPair` API.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` consumer-docs & migration audit): ✅ replace raw `context: &[u8]` on `ml_dsa` (and `slh_dsa` if kept) with typed `Context<'a>` (`Context::EMPTY` / `Context::new(&[u8]) -> Result<Self, Error>`) to make `(context, message)` swaps unrepresentable (rejected: doc-only warning; dropping).

1. **Typed `Context<'a>` (`rind/src/high/signature/ml_dsa.rs`, `slh_dsa.rs` if present, `rind/src/lib.rs`):**
   - Define `pub struct Context<'a>(&'a [u8]);` (shared or re-exported in `rind::ml_dsa::Context` and `rind::slh_dsa::Context` if `slh_dsa` remains) with `pub const EMPTY: Self = Self(&[]);`, `pub const fn new(bytes: &'a [u8]) -> Result<Self, Error>` (failing with `Error::WrongLength` for `bytes.len() > 255`), `pub const fn as_bytes(&self) -> &'a [u8]`, `AsRef<[u8]>`, `Clone`, `Copy`, `Debug`, `PartialEq`, and `Eq`.
   - Change `ml_dsa::KeyPair::sign(&self, context: Context<'_>, message: &[u8])`, `KeyPair::signer(&self, context: Context<'_>) -> Signer<'_, P>` (now infallible since `Context` validates `<= 255` at construction), `PublicKey::verify(&self, context: Context<'_>, message: &[u8], signature: &[u8])`, and `PublicKey::verifier(&self, context: Context<'_>) -> Verifier<'_, P>` (also infallible). Apply the matching signature change to `slh_dsa::KeyPair::sign` and `PublicKey::verify` if `slh_dsa` is still present.
2. **Update callers & docs:**
   - Update `rind-rustls/src/{sign.rs, verify.rs}`, `rind-aws-lc-rs/src/pqdsa.rs`, `rind-bench`, `fuzz`, `rind-tests`, `rind/src/lib.rs` doctests, and `docs/migrating/guide.md`.
   - Add unit tests confirming `Context::EMPTY` matches `Context::new(b"").unwrap()`, `Context::new(&[0u8; 255])` succeeds, `Context::new(&[0u8; 256])` returns `Err(Error::WrongLength)`, and `compile_fail` doctest confirming swapping `(message, Context::EMPTY)` fails to compile.
3. **Proofs & verification:**
   - Re-extract with Aeneas and update ML-DSA (and SLH-DSA, if kept) Lean proofs (`MlDsaSigning`, `MlDsaCall`, `SlhDsa`).
   - Run `just prove lean --changed`, `admin/ctgrind`, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - coordinates pre-1.0 API breaking changes
- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - sibling typed-wire-input cleanup
