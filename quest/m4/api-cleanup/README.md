# Clean up rind's pre-1.0 public API for safety, footprint, and consistency

## Goal

Coordinate `rind`'s pre-1.0 public API cleanup quests (`cargo-features-std-alloc-wasm`, `hpke-typing-and-must-use`, `infallible-typed-seeds-and-remove-kem-message`, `ml-dsa-typed-context`, `monomorphic-agreement`, `monomorphic-cipher-and-key-wrap`, `oaep-typed-label-and-must-use`, `rsa-key-floors-and-oid-separation`, and `rsa-public-key-floor-and-pss-any-salt`) in parallel alongside the four monomorphic symmetric/ECDSA quests promoted to `m1/foundations/`.

Non-goals: gating these independent child quests on the promoted `m1/foundations/` quests (the end-to-end closing verification sweep that waits on both sets lives in [verify-pre-1-0-api](/quest/m4/verify-pre-1-0-api.md)), changing adapter upstream APIs, or keeping both `&'static Algorithm` and typed symmetric APIs side by side.

## Plan

All independent children in this directory may run in parallel; only per-quest dependencies (such as `cargo-features-std-alloc-wasm` requiring `delete-libcrux-and-cfg-if-from-rind`) serialize individual quests.

Moved the `[M]` closing verification sweep and its `## Required` links to [verify-pre-1-0-api](/quest/m4/verify-pre-1-0-api.md) on 2026-12-28 (`/quest-plan` parallel-unblocking audit) because `## Required` on an epic's `README.md` gates every child in its directory under Quest's model.

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ keep this epic unblocked alongside the 6 open PRs (`#3153`, `#3161`, `#3162`, `#3164`, `#3165`, `#3171`), fold `hkdf::Prk::<H>::from_uniform_bytes` into [monomorphic-hmac-hkdf-pbkdf2](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) and typed `ecdsa::KeyPair::<S>::from_scalar_and_public_key` into [monomorphic-ecdsa](/quest/m1/foundations/monomorphic-ecdsa.md), keep [rsa-public-key-floor-and-pss-any-salt](/quest/m4/api-cleanup/rsa-public-key-floor-and-pss-any-salt.md), and drop `in-place-open-must-use-slice` (`PlaintextSlice<'a>`), `agreement-and-hpke-strict-encodings`, and the X9.62 `legacy::*_x962` half of `ecdsa-strict-encodings-and-typed-scalar` (rejected: re-gating this epic behind `m1/foundations/`; keeping `PlaintextSlice<'a>` or adding 8 `*_x962` legacy helpers across 5 adapters while `crt-and-x962-hybrid.md` already signs `x962Hybrid`).

## Related

- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m4/verify-pre-1-0-api.md) - closing verification sweep waiting on this epic and the promoted `m1/foundations/` monomorphic quests
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - promoted to `m1/foundations/` so `AeadDispatch` and `QuicDispatch` retire in `m1`
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - promoted to `m1/foundations/` so `DigestDispatch` and `DigestAlgorithm` retire in `m1`
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - promoted to `m1/foundations/` so `HmacDispatch` retires in `m1`
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m1/foundations/monomorphic-ecdsa.md) - promoted to `m1/foundations/` so `EcdsaDispatch` retires directly to monomorphic types without enum-dispatch churn
