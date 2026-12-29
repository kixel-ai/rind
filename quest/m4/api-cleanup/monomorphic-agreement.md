# [L] Monomorphic typed agreement API with cached parsed public keys

## Goal

Replace `rind::agreement`'s dynamic `&'static Algorithm` dispatch with monomorphic generic types parameterized by sealed curve markers — folding the cached parsed point and `agree(&PublicKey)` work (previously scoped in deleted `agreement-agree-public-key.md` and draft PR [#3111](https://github.com/kixel-ai/rind/pull/3111)) into one coordinated breaking change so callers, adapters, and Lean proofs migrate once:

- Define uninhabited curve markers (`X25519`, `EcdhP256`, `EcdhP384`, `EcdhP521`) implementing sealed `agreement::Algorithm` (Aeneas-clean, omitting `UnwindSafe`/`RefUnwindSafe` supertraits and implementing both explicitly on the public wrapper types, matching `kem::Algorithm` and `aead::Algorithm`) plus a sealed `agreement::NistCurve` subtrait implemented for `EcdhP256`, `EcdhP384`, and `EcdhP521`.
- Parameterize `agreement::PrivateKey<A: Algorithm>`, `agreement::PublicKey<A: Algorithm>`, `agreement::SharedSecret<A: Algorithm>`, and `agreement::Scalar<A: Algorithm>` over `A`, storing the concrete curve key and fixed-size encoding directly (shrinking `PrivateKey<X25519>` from 384 B in `#3111` to ~64 B and `PublicKey<X25519>` from 144+ B to 32 B) so naming one curve links only that curve's code by monomorphization.
- Cache the validated parsed curve point inside `PublicKey<A>` (supporting uncompressed, compressed, and hybrid NIST points in `PublicKey::new` / `from_spki`), and change `PrivateKey::<A>::agree(&self, peer: &PublicKey<A>) -> Result<SharedSecret<A>, Error>` to agree directly on the cached point — making cross-curve agreement a compile-time error instead of a runtime `Error::Unsupported`.
- Restrict `PrivateKey::from_sec1` to `impl<A: NistCurve> PrivateKey<A>` (matching how `kem::MlKem` restricts FIPS 203 expanded decapsulation keys off `XWing`), so `PrivateKey::<X25519>::from_sec1` fails to compile instead of always returning an error at runtime.
- Keep `rind::hpke` runtime-negotiated per the 2026-12-25 decision ([hpke-typing-and-must-use](/quest/m4/api-cleanup/hpke-typing-and-must-use.md)); HPKE dispatches internally onto concrete `agreement::PrivateKey<A>` and `PublicKey<A>`.

All workspace callers, adapters, tests, benchmarks, `docs/migrating/guide.md`, and Lean proofs pass.

Non-goals: keeping `&'static Algorithm` or raw-slice `agree(&[u8])` alongside `PrivateKey<A>::agree(&PublicKey<A>)` (one way to do each job per `AGENTS.md`), monomorphizing `rind::hpke` suites (kept runtime-negotiated for TLS ECH), or changing adapter upstream APIs.

## Plan

Decided 2026-12-12 (maintainer, `/quest-plan`): ✅ change `agreement::PrivateKey::agree` to take `&PublicKey` and cache the parsed point inside `PublicKey` (rejected: keeping `agree(&[u8])` and adding `agree_public(&PublicKey)`; dropping the change).

Amended 2026-12-28 (maintainer, `/quest-plan` rewrite-spike audit): ✅ monomorphize `rind::agreement` (`PrivateKey<A>`, `PublicKey<A>`, `SharedSecret<A>`, `Scalar<A>` over sealed `Algorithm`, superseding draft PR [#3111](https://github.com/kixel-ai/rind/pull/3111)) and restrict `PrivateKey::from_sec1` to a sealed `NistCurve` subtrait (matching `kem::MlKem`), while keeping `rind::hpke` runtime-negotiated (rejected: keeping `agreement` on `&'static Algorithm` as in `#3111`; monomorphizing `hpke` too; keeping `from_sec1` on all `A: Algorithm` returning runtime `Err` for `X25519`).

Implementation steps:

1. **Monomorphic `agreement` trait and wrappers (`rind/src/high/agreement.rs`):**
   - Define `pub enum X25519 {}`, `EcdhP256 {}`, `EcdhP384 {}`, `EcdhP521 {}` implementing sealed `agreement::Algorithm` (hidden concrete `Private`, `Public`, `Secret`, `ScalarBytes` associated types, following `rind/src/high/kem.rs` and [PR #2699](https://github.com/kixel-ai/rind/pull/2699)'s Aeneas pattern with explicit `UnwindSafe`/`RefUnwindSafe` impls + compile-time assertions) and sealed `agreement::NistCurve` for the three NIST curves.
   - Implement `PrivateKey<A>` (`generate`, `from_scalar`, `from_pkcs8`, `public_key`, `agree(&self, peer: &PublicKey<A>)`, `to_pkcs8`, `to_scalar`), `impl<A: NistCurve> PrivateKey<A>` (`from_sec1`), `PublicKey<A>` (`new`, `from_spki`, `to_spki`, `AsRef<[u8]>`), `SharedSecret<A>` (`AsRef<[u8]>`, `#[must_use]`), and `Scalar<A>` (`AsRef<[u8]>`).
   - Keep `Zeroable` / whole-value drop zeroing (`low::zeroise_value`, `rind/src/zeroize_on_drop.rs`, `rind-tests/tests/zeroing.rs`) on `PrivateKey<A>`, `SharedSecret<A>`, and `Scalar<A>`, and ensure `PrivateKey::public_key` builds `PublicKey<A>` directly from the curve's derived point without re-validating bytes.
   - Update `rind/src/lib.rs`, `docs/architecture.md`, `docs/migrating/guide.md`, and `rind/src/high/agreement.rs` linking docs so they reflect that `agreement` now links only the named curve.
2. **Update workspace callers and adapters:**
   - Update `rind/src/high/hpke.rs` (internal match onto concrete `PrivateKey<A>` / `PublicKey<A>`, still hashing wire `enc` bytes per RFC 9180 while passing parsed `PublicKey<A>` to `agree`).
   - Update `rind-rustls`, `rind-ring`, `rind-aws-lc-rs`, `rind-dimpl`, `rind-str0m`, `rind-bench`, `fuzz`, `rind-tests`, and `admin/build-cost-fixtures`. In both `rind-ring` and `rind-rustls` (including hybrid groups such as `secp256r1MLKEM768` / `secp384r1MLKEM1024`), explicitly reject any NIST peer share that does not start with `0x04` before calling `PublicKey::new` (preserving TLS 1.3 and `ring`'s uncompressed-only NIST share policy that raw `agree(&[u8])` enforced previously), and add a `rind-rustls` test asserting that compressed (`0x02`/`0x03`) and hybrid (`0x06`/`0x07`) NIST shares fail with `InvalidKeyShare`.
   - Verify dead-code stripping: confirm via `nm --defined-only` that an X25519-only binary using `rind::agreement` links zero P-256, P-384, or P-521 symbols, and record `size_of` reductions for `PrivateKey<X25519>` and `PublicKey<X25519>`.
3. **Proofs & validation:**
   - Re-extract with Aeneas and update agreement, HPKE, and drop-glue Lean proofs across `x86_64`, `aarch64`, `portable`, and `mcu` (reusing `#3111`'s `sec1Outcome` / parsed-point agreement proof structure where helpful, while dropping obsolete `*_agree_other` runtime-mismatch theorems).
   - Verify with `just prove lean --changed`, `admin/ctgrind`, `rind-tests/tests/zeroing.rs`, paired `swole` benchmarks, and `just ci`.
   - Mark the PR as breaking (`feat!:`) per `docs/stability.md` and close superseded draft PR `#3111`.

## Hosts

- linux - Charon/Aeneas extraction, Lean proof checking, and `admin/ctgrind` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Type HPKE encapsulated keys, add detached-tag HPKE methods, and enforce #[must_use] on signatures and secrets](/quest/m4/api-cleanup/hpke-typing-and-must-use.md) - sibling `m4/api-cleanup` quest keeping `hpke` runtime-negotiated
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - sibling monomorphic elliptic-curve API
- [Monomorphic typed cipher and AES key-wrap APIs with move-only stream nonces](/quest/m4/api-cleanup/monomorphic-cipher-and-key-wrap.md) - sibling monomorphic `m4/api-cleanup` quest
- [Restrict native agreement and HPKE peer keys to strict standard EC encodings](/quest/m4/api-cleanup/agreement-and-hpke-strict-encodings.md) - follow-up that tightens `PublicKey<A>::new` to uncompressed-only (`0x04`) and removes the temporary manual `0x04` checks in `rind-rustls` and `rind-ring`
