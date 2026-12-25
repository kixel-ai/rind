# [L] Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them

## Goal

Retire Rind's hand-rolled asymmetric Rust dispatch and wrapper models (`Dispatch`, `EcdsaDispatch`, `RsaDispatch`, `RsaOaepApi`, `RsaOaepLoad`, `AnyKey`, and HPKE's `Setup`/`Constructors` dispatch shims) by restructuring the Rust so Aeneas translates the high-level API directly: replace function-pointer dispatch in asymmetric `high/` modules (`agreement`, `signature/{ecdsa,rsa,any}`, `oaep`, `hpke`) with `pub const` algorithm descriptors + `#[inline]` `AlgorithmId` `match` (keeping `&X25519`, `&ECDSA_P256_SHA256_ASN1`, etc. call-site syntax; 0.7 semver break for `static` → `const`).

Delete every retired hand-model file, its quote check in `admin/check-hand-model-quotes`, and its entries in `admin/foundation-sources.toml`, `proofs/docs/hand-models.md`, and `HUMAN_REVIEWED_FOUNDATIONS`.

Non-goals: symmetric/hash dispatch (`digest`, `hmac`, `aead`, `aead/quic`, owned by [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md)); waiting on upstream `AeneasVerif/aeneas#1500`; changing asymmetric callers' `&ALGORITHM` syntax to generic type parameters; or retiring truly upstream-blocked models (`ReuseCache` atomics, `Entry` `Cell`, raw-pointer `zeroise`, remaining `Core.lean` items — tracked in [aeneas-fn-pointers](/quest/m4/aeneas-fn-pointers.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, superseding the 2026-12-06 `#1584` decision to hold dispatch models in `m4`):
- ✅ Adopt `pub const` + `#[inline]` `AlgorithmId` `match` across asymmetric `high/` modules in `m1` to delete `*Dispatch.lean` hand-models and hundreds of manual `@kixelated` foundation signatures (rejected: keeping fn-pointer dispatch in `m4`).

Amended 2026-12-25 (maintainer, `/quest-plan` backlog reconciliation of [kixel-ai/rind#2798](https://github.com/kixel-ai/rind/pull/2798) vs. [kixel-ai/rind#2805](https://github.com/kixel-ai/rind/pull/2805)):
- ✅ Use `#2805`'s monomorphic generic APIs ([monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md) and [monomorphic-digest-hmac-hkdf](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md), promoted to `m1/foundations/`) for `digest`, `hmac`, `aead`, and `aead/quic`, dropping Slice 2 from this quest so symmetric dispatch and its Lean proofs migrate once (rejected: keeping Slice 2's `pub const` + `&ALGORITHM` and deleting `#2805`'s monomorphic quests). It also dropped Slice 1's interim `Digest { id }`, which landed first in [kixel-ai/rind#2838](https://github.com/kixel-ai/rind/pull/2838).

**Empirical binary-size spike (`admin/build-cost-fixtures/rind`, default `cargo build --release`, no LTO, 2026-12-24):**
- Baseline (fn pointers + `Ops<C>`): `1,160,504` B stripped (`text = 1,141,750`).
- `pub static` + `#[inline]` enum `match`: `2,153,048` B (+992 KB / +85.5%; `pub static` is opaque across crates without LTO).
- `pub const` + `#[inline]` enum `match`: `1,543,176` B (+382 KB / +32.9%; **100% dead-strips MD5, SHA-1, SHA-3, SHA-512, P-384/P-521 keygen, and ChaCha20 key setup**; remaining +382 KB is `p384`/`p521` `diffie_hellman` + `chacha20` `seal`/`open` because multi-KB `Drop` enums lose their tag across `sret`; real `rind-rustls` / MoQ binaries link all TLS algorithms anyway so delta there is ~0 KB).

**Execution slices (parallelizable by module family; each lands as its own PR; slice 1, the internal refactors, landed in [PR #2838](https://github.com/kixel-ai/rind/pull/2838)):**
2. **Key agreement & HPKE dispatch (`agreement`, `hpke`)**:
   - Switch `agreement::{X25519, ECDH_P256, ECDH_P384, ECDH_P521}` to `pub const` and replace `Algorithm` / `Keyed::Ops` function pointers with `#[inline]` `match`; delete `Dispatch.lean`.
   - Replace HPKE's boxed `PrivateOps` / `PublicOps` and KEM `Ops` function-pointer tables with enum dispatch; delete `Setup/FunsExternal.lean` and `Constructors/FunsExternal.lean` dispatch shims.
3. **Signature & OAEP dispatch (`ecdsa`, `rsa`, `oaep`, `any`)**:
   - Switch ECDSA, RSA, and OAEP `VerificationAlgorithm` / `SigningAlgorithm` / `OaepAlgorithm` descriptors to `pub const` and replace `VerifyOps` / `EcdsaOps` / `Rsa` / `Oaep` / `AnyKey` function pointers with `#[inline]` `match`; delete `EcdsaDispatch.lean`, `RsaDispatch.lean`, `RsaOaepApi.lean`, `RsaOaepLoad.lean`, and `AnyKey.lean`.
4. **Validation per slice**:
   - Mark the first `static` → `const` PR with `!` (breaking semver for 0.7; verify all workspace adapters compile cleanly with `&ALGORITHM` syntax unchanged, updating any `std::ptr::eq` or `static` signature checks if present).
   - Run `just prove lean --changed`, `admin/ledger check`, `admin/check-hand-model-quotes`, and `just ci`; verify no published benchmark row regresses beyond `AGENTS.md`'s budget.

## Hosts

- linux - Aeneas extraction and Lean proof checking run on Linux (`azure-x64` or `azure-arm`)

## Related

- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - owns retiring `AeadDispatch` and `QuicDispatch` via monomorphic `Key<A>` / `HeaderProtectionKey<A>`
- [Monomorphic typed digest, HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-digest-hmac-hkdf.md) - owns retiring `DigestDispatch`, `DigestAlgorithm`, and `HmacDispatch` via monomorphic hash markers
- [Every hand model of untranslated Rust is retired](/quest/m4/aeneas-fn-pointers.md) - retains only upstream-blocked remnants (`ReuseCache`, `Cell`, raw pointers, `Sealer` borrows, remaining `Core.lean`)
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - ensures translated dispatch units do not pull unrelated unaudited models into clean rows
- [Trim unused and avoidable stdlib hand-models from Rind/Core.lean](/quest/m1/foundations/trim-core-hand-models.md) - shrinks the remaining `core-or-shim` signing surface
- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - avoids signing thousands of lines of `*Dispatch.lean` hand-models
