# [L] Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them

## Goal

Retire Rind's hand-rolled asymmetric Rust dispatch and wrapper models (`Dispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`, and HPKE's `Setup`/`Constructors` dispatch shims) by restructuring the Rust so Aeneas translates the high-level API directly: replace function-pointer dispatch in asymmetric `high/` modules (`agreement`, `signature/rsa`, `oaep`, `hpke`) with `pub const` algorithm descriptors + `#[inline]` `AlgorithmId` `match` (keeping `&X25519`, `&RSA_PKCS1_2048_8192_SHA256`, etc. call-site syntax; 0.6 semver break for `static` → `const`).

Delete every retired hand-model file, its inline `-- quote:` directives checked by `admin/proof-quotes-hand-models`, and its entries in `admin/foundation-sources.toml`, `proofs/docs/hand-models.md`, and `HUMAN_REVIEWED_FOUNDATIONS`.

Non-goals: symmetric/hash dispatch (`digest`, `hmac`, `aead`, `aead/quic`, owned by [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md)); ECDSA and `AnyKey` dispatch (`signature/{ecdsa,any}`, paused from Slice 3 / [#2973](https://github.com/kixel-ai/rind/pull/2973) and moved to [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md), since `rind::KeyPair::from_pkcs8` calls `ecdsa::KeyPair::from_pkcs8`); waiting on upstream `AeneasVerif/aeneas#1500`; changing RSA/OAEP callers' `&ALGORITHM` syntax to generic type parameters; or retiring truly upstream-blocked models (`ReuseCache` atomics, `Entry` `Cell`, raw-pointer `zeroise`, remaining `Core.lean` items — tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, superseding the 2026-12-06 `#1584` decision to hold dispatch models in `m4`):
- ✅ Adopt `pub const` + `#[inline]` `AlgorithmId` `match` across asymmetric `high/` modules in `m1` to delete `*Dispatch.lean` hand-models and hundreds of manual `@kixelated` foundation signatures (rejected: keeping fn-pointer dispatch in `m4`).

Amended 2026-12-25 (maintainer, `/quest-plan` backlog reconciliation of [kixel-ai/rind#2798](https://github.com/kixel-ai/rind/pull/2798) vs. [kixel-ai/rind#2805](https://github.com/kixel-ai/rind/pull/2805)):
- ✅ Use `#2805`'s monomorphic generic APIs ([monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md), promoted to `m1/foundations/`) for `digest`, `hmac`, `aead`, and `aead/quic`, dropping Slice 2 from this quest so symmetric dispatch and its Lean proofs migrate once (rejected: keeping Slice 2's `pub const` + `&ALGORITHM` and deleting `#2805`'s monomorphic quests). It also dropped Slice 1's interim `Digest { id }`, which landed first in [kixel-ai/rind#2838](https://github.com/kixel-ai/rind/pull/2838).

Amended 2026-12-27 (maintainer, `/quest-plan` PR audit):
- ✅ Keep [PR #3012](https://github.com/kixel-ai/rind/pull/3012)'s Aeneas wins, measure real `hpke`/adapter binary bloat and reconcile linking docs in [audit-hpke-agreement-linking-and-docs](/quest/m1/foundations/audit-hpke-agreement-linking-and-docs.md), and **pause [PR #2973](https://github.com/kixel-ai/rind/pull/2973) for ECDSA** in favor of [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md) (promoted to `m1/foundations/`) so ECDSA migrates once without enum-dispatch binary bloat or double semver churn (rejected: reverting `#3012`; proceeding with `#2973` on ECDSA).

**Empirical binary-size spike (`admin/build-cost-fixtures/rind`, default `cargo build --release`, no LTO, 2026-12-24):**
- Baseline (fn pointers + `Ops<C>`): `1,160,504` B stripped (`text = 1,141,750`).
- `pub static` + `#[inline]` enum `match`: `2,153,048` B (+992 KB / +85.5%; `pub static` is opaque across crates without LTO).
- `pub const` + `#[inline]` enum `match`: `1,543,176` B (+382 KB / +32.9%; note this fixture does not import `hpke` or call `agreement::PrivateKey::{to_pkcs8, to_scalar}` — see [audit-hpke-agreement-linking-and-docs](/quest/m1/foundations/audit-hpke-agreement-linking-and-docs.md) for the real `hpke`/adapter measurement).

**Execution slices (parallelizable by module family; each lands as its own PR; slice 1, the internal refactors, landed in [PR #2838](https://github.com/kixel-ai/rind/pull/2838), and slice 2, `agreement` and `hpke`, in [PR #3012](https://github.com/kixel-ai/rind/pull/3012)):**
3. **RSA and OAEP dispatch (`rsa`, `oaep` — excluding `ecdsa` and `any`)**:
   - Switch RSA and OAEP `VerificationAlgorithm` / `SigningAlgorithm` / `OaepAlgorithm` descriptors to `pub const` and replace `VerifyOps` / `Rsa` / `Oaep` function pointers with `#[inline]` `match` (leaving `ecdsa` and `any` / `AnyKey.lean` to [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md)); delete `RsaDispatch.lean`, `RsaOaepApi.lean`, and `RsaOaepLoad.lean`.
   - Measure stripped release binary-size impact on `rsa`-only and adapter fixtures before landing, and document any linking implications honestly in `docs/architecture.md`.
4. **Validation per slice**:
   - Mark the `static` → `const` PR with `!` (breaking semver for 0.6; update `.release-plz.toml` and `docs/migrating/guide.md`; verify all workspace adapters compile cleanly with `&ALGORITHM` syntax unchanged, updating any `std::ptr::eq` or `static` signature checks if present).
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/proof-quotes-hand-models`, and `just ci`; verify no published benchmark row regresses beyond `AGENTS.md`'s budget.

## Hosts

- linux - Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Measure #3012 hpke/adapter binary bloat and reconcile linking documentation](/quest/m1/foundations/audit-hpke-agreement-linking-and-docs.md) - measures real `hpke`/adapter bloat from Slice 2 and reconciles linking docs
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - owns retiring `EcdsaDispatch` and `AnyKey.lean` via monomorphic `ecdsa::KeyPair<S>` / `PublicKey<S>` instead of Slice 3 enum dispatch
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - owns retiring `AeadDispatch` and `QuicDispatch` via monomorphic `Key<A>` / `HeaderProtectionKey<A>`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - owns retiring `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` via monomorphic hash markers
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - retains only upstream-blocked remnants (`ReuseCache`, `Cell`, raw pointers, `Sealer` borrows, remaining `Core.lean`)
- [Trim avoidable stdlib hand-models from Rind/Core.lean](/quest/m1/foundations/trim-core-hand-models.md) - shrinks the remaining `core-or-shim` signing surface
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - avoids signing thousands of lines of `*Dispatch.lean` hand-models
