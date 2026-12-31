# [L] Monomorphic typed ECDSA API with compile-time digest hash matching

## Goal

Replace `rind::ecdsa`'s dynamic `&'static SigningAlgorithm` / `&'static VerificationAlgorithm` descriptors with monomorphic generic types parameterized by sealed scheme markers, making digest-hash mismatches uncompilable and linking only the named curve's code automatically:

- Define sealed `ecdsa::Scheme` (with associated `type Hash: digest::Algorithm`, `type ScalarBytes: AsRef<[u8]> + Copy` — `[u8; 32]`/`[u8; 48]`/`[u8; 66]` — curve, and encoding) implemented for uninhabited scheme markers (e.g. `P256Sha256Asn1`, `P256Sha256Fixed`, `P384Sha384Asn1`, `P384Sha384Fixed`, `P521Sha512Asn1`, `P521Sha512Fixed`, and the remaining curve/hash/encoding combinations `rind::ecdsa` exposes today).
- Parameterize `ecdsa::PublicKey<S: Scheme>` and `ecdsa::KeyPair<S: Scheme>` over `S`, storing the concrete curve key directly without dynamic `Ops` function pointers or enum bloat, and change `ecdsa::KeyPair::<S>::from_scalar_and_public_key` from `(&[u8], &[u8])` to `(scalar: &S::ScalarBytes, public_key: &ecdsa::PublicKey<S>) -> Result<Self, Error>` (making `(scalar, public_key)` swaps, wrong-length scalars, and cross-curve public keys compile-time errors).
- Type `PublicKey::<S>::verify_digest(&self, digest: &digest::Digest<S::Hash>, signature: &[u8]) -> Result<(), Error>` and `KeyPair::<S>::sign_digest(&self, digest: &digest::Digest<S::Hash>) -> Result<Signature, Error>` over `S::Hash` so passing a digest from a mismatched hash algorithm is a compile-time error instead of a runtime `Error::Unsupported`.
- Update `rind::KeyPair` (`rind/src/high/signature/any.rs`) to hold concrete `ecdsa::KeyPair<P256Sha256Asn1>` / `P384Sha384Asn1` / `P521Sha512Asn1` variants (or preserve multi-hash signing where adapters need it via concrete helpers without dynamic `Ops`).

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and ECDSA Lean proofs pass.

Non-goals: keeping `&'static SigningAlgorithm` / `&'static VerificationAlgorithm` alongside `KeyPair<S>` / `PublicKey<S>` (one way to do each job per `AGENTS.md`), or changing `ed25519` / `ml_dsa` / `rsa`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan`): ✅ monomorphize `rind::ecdsa` so `verify_digest`/`sign_digest` bind `Digest<S::Hash>` at compile time (rejected: keeping `ecdsa` on `&'static Algorithm` with runtime hash matching).

Amended 2026-12-27 (maintainer, `/quest-plan` PR audit): ✅ promoted from `m4/api-cleanup` to `m1/foundations/` and paused [PR #2973](https://github.com/kixel-ai/rind/pull/2973)'s ECDSA enum-dispatch slice so ECDSA migrates directly to monomorphic types once without double semver churn or enum-dispatch binary bloat (rejected: landing `#2973` enum-dispatch on ECDSA first).

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ fold typed `ecdsa::KeyPair::<S>::from_scalar_and_public_key(&S::ScalarBytes, &ecdsa::PublicKey<S>)` directly into this unstarted quest while dropping the separate X9.62 `ecdsa::legacy::*_x962` split from `#3145` (rejected: keeping a separate follow-up quest; adding 4 `ecdsa::legacy::*_x962` functions across 5 adapters while `crt-and-x962-hybrid.md` already signs `x962Hybrid`).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promote from `m1/foundations/` into `m0` as a `rind` `0.6.0` release blocker (holding `0.6.0` for the remaining monomorphic/RSA breaking API wave, waiting on claimed [PR #3152](https://github.com/kixel-ai/rind/pull/3152) in `m1` rather than moving claimed `monomorphic-digest.md`).

1. **Monomorphic `ecdsa` trait and marker design (Aeneas-clean):**
   - Define sealed `ecdsa::Scheme` with `type Hash: digest::Algorithm`, `type ScalarBytes: AsRef<[u8]> + Copy` (`[u8; 32]` for P-256, `[u8; 48]` for P-384, `[u8; 66]` for P-521), and hidden concrete curve key/signing ops, following [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern (no `UnwindSafe`/`RefUnwindSafe` supertraits on the sealed trait; explicit impls + compile-time `const` assertions on `PublicKey<S>` and `KeyPair<S>`).
   - Type `ecdsa::KeyPair::<S>::from_scalar_and_public_key(scalar: &S::ScalarBytes, public_key: &ecdsa::PublicKey<S>) -> Result<Self, Error>` (and `ecdsa::Scalar<S>::as_bytes(&self) -> &S::ScalarBytes` if `Scalar` is typed), adding a `compile_fail` doctest confirming swapping `(public_key, scalar)` or mixing P-256/P-384 fails to compile.
   - Keep `KeyPair<S>` wiping its whole value on drop (`low::zeroise_value`, `ZeroizeOnDrop` in `rind/src/zeroize_on_drop.rs`, verified by `rind-tests/tests/zeroing.rs`).
   - Delete `check_digest` and the runtime `Error::Unsupported` mismatch branch from `verify_digest` and `sign_digest`.
2. **Update workspace callers, `any.rs`, and adapters:**
   - Update `rind/src/high/signature/any.rs` to hold concrete `ecdsa::KeyPair<S>` variants and replace its `POST_QUANTUM` function-pointer table with direct `match` dispatch so Aeneas translates `rind::KeyPair::from_pkcs8` directly and retires `AnyKey.lean` (alongside `EcdsaDispatch.lean`).
   - Update `rind-rustls/src/{sign.rs, verify.rs}`, `rind-ring/src/signature.rs`, `rind-aws-lc-rs/src/signature.rs`, `rind-rcgen`, `rind-dimpl`, `rind-str0m`, `rind-jsonwebtoken`, `rind-bench`, `fuzz`, `rind-tests`, and `docs/migrating/guide.md`.
   - Confirm dead-code stripping: a binary using only `P256Sha256Asn1` links neither P-384 nor P-521 code.
3. **Proofs & validation:**
   - Re-extract with Aeneas and update ECDSA and `AnyKey` Lean proofs (`P256Ecdsa`, `P384Ecdsa`, `P521Ecdsa`, `EcdsaPublicKey`, `AnyKey`), deleting `EcdsaDispatch.lean` and `AnyKey.lean` across x86_64, aarch64, and portable.
   - Reuse what still fits from the paused enum-dispatch branch [`quest/enum-dispatch-ecdsa-paused`](https://github.com/kixel-ai/rind/tree/quest/enum-dispatch-ecdsa-paused) (`d8c7b242b`), split from [PR #2973](https://github.com/kixel-ai/rind/pull/2973): it translates `ecdsa` and `rind::KeyPair::from_pkcs8`, turns `any.rs`'s `POST_QUANTUM` table into a `match`, drops ML-DSA's `UnwindSafe` supertraits, and adds an `AnyKey` family to `admin/prove`.
   - Verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, paired `swole` benchmarks, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md`.

## Hosts

- linux - Lean proof checking and Aeneas extraction run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: [PR #3152](https://github.com/kixel-ai/rind/pull/3152) ([monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)) lands on `main`, introducing typed `digest::Digest<H>` and `digest::Algorithm` markers that `ecdsa::Scheme::Hash` binds to. Check with `gh pr view 3152 --repo kixel-ai/rind --json state`.

## Related

- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - introduces typed `digest::Digest<H>` and `digest::Algorithm` markers
- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - closing `0.6.0` API verification sweep waiting on this quest
