# Clean up rind's pre-1.0 public API for safety, footprint, and consistency

## Goal

Coordinate the two remaining claimed `m4` pre-1.0 public API cleanup quests (`monomorphic-agreement`, PR `#3238`, and `rsa-key-floors-and-oid-separation`, PR `#3171`) alongside [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md) (PR `#3152` in `m1/foundations/`) and the four unclaimed `0.6.0` breaking-wave quests promoted to `m0` ([monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md), [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md), [rsa-public-key-floor-and-pss-any-salt](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md), and [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md)).

Non-goals: gating these independent child quests on the other `m0`/`m1` quests (the end-to-end closing verification sweep that waits on the full wave lives in [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md)), changing adapter upstream APIs, or keeping both `&'static Algorithm` and typed symmetric APIs side by side.

## Plan

All independent children in this directory may run in parallel; only per-quest dependencies serialize individual quests.

Moved the `[M]` closing verification sweep and its `## Required` links to [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) on 2026-12-28 (`/quest-plan` parallel-unblocking audit) because `## Required` on an epic's `README.md` gates every child in its directory under Quest's model.

Amended 2026-12-29 (maintainer, `/quest-plan` 24h PR audit): ✅ keep this epic unblocked alongside the 6 open PRs (`#3153`, `#3161`, `#3162`, `#3164`, `#3165`, `#3171`), fold `hkdf::Prk::<H>::from_uniform_bytes` into [monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) and typed `ecdsa::KeyPair::<S>::from_scalar_and_public_key` into [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md), keep [rsa-public-key-floor-and-pss-any-salt](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md), and drop `in-place-open-must-use-slice` (`PlaintextSlice<'a>`), `agreement-and-hpke-strict-encodings`, and the X9.62 `legacy::*_x962` half of `ecdsa-strict-encodings-and-typed-scalar` (rejected: re-gating this epic behind `m1/foundations/`; keeping `PlaintextSlice<'a>` or adding 8 `*_x962` legacy helpers across 5 adapters while `crt-and-x962-hybrid.md` already signs `x962Hybrid`).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promoted the four unclaimed `0.6.0` breaking-wave quests (`monomorphic-hmac-hkdf-pbkdf2`, `monomorphic-ecdsa`, `rsa-public-key-floor-and-pss-any-salt`, and `verify-pre-1-0-api`) into `m0`, leaving only claimed PRs `#3171` and `#3238` here (and `#3152` in `m1/foundations/`).

## Related

- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - closing `0.6.0` verification sweep promoted to `m0`
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - claimed PR `#3152` remaining in `m1/foundations/`
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) - promoted to `m0` as a `0.6.0` blocker (retires `HmacDispatch` and closes `#3157`)
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m0/monomorphic-ecdsa.md) - promoted to `m0` as a `0.6.0` blocker (retires `EcdsaDispatch` and `AnyKey`)
- [Enforce 2048-bit floor on rsa::PublicKey and move PSS_*_ANY_SALT to verify::legacy](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md) - promoted to `m0` as a `0.6.0` blocker
