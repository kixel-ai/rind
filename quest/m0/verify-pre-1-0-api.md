# [M] Verify rind's pre-1.0 public API surface end-to-end

## Goal

After the remaining pre-1.0 / `0.6.0` API cleanup quests ([monomorphic-hmac-hkdf-pbkdf2](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md), [monomorphic-ecdsa](/quest/m0/monomorphic-ecdsa.md), [rsa-public-key-floor-and-pss-any-salt](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md), and the three claimed PRs `#3152`, `#3171`, `#3238`) merge, verify `rind`'s pre-1.0 public API surface end-to-end: `README.md`, `docs/architecture.md`, `docs/migrating/guide.md`, `docs/platforms.md`, `docs/randomness.md`, `docs/stability.md`, and rustdoc examples match every settled change, zero stale references to removed or renamed items (`hkdf::Okm`, `hkdf::Prk::new`, `kem::Message`, `rsa::PublicKey::new`, `rsa::EncryptingKey::new`, old `&'static Algorithm` APIs on `aead`/`aead::gcm`/`agreement`/`cipher`/`key_wrap`/`digest`/`hmac`/`hkdf`/`pbkdf2`/`ecdsa`, old `aead::Key::open_*` / `agreement::PrivateKey::agree(&[u8])` / `hpke::Recipient::new(&[u8])` / `digest::Context::finish` / `hmac::Context::sign` / raw `&[u8]` context `ml_dsa` or raw `&[u8]` label `rsa` OAEP signatures, `rsa::KeyPair::prime_bits` or `rsa::verify::PSS_*_ANY_SALT` outside `legacy`, `__ctgrind` Cargo feature) remain anywhere in the workspace, and `just ci --all`, `admin/prove`, and `quest check` pass cleanly.

Non-goals: changing adapter upstream APIs or keeping both `&'static Algorithm` and typed symmetric APIs side by side.

## Plan

Moved out of `quest/m4/api-cleanup/README.md` on 2026-12-28 (`/quest-plan` parallel-unblocking audit) so its `## Required` links on the promoted `m1/foundations/` quests gate only this closing sweep rather than accidentally gating every independent child inside `quest/m4/api-cleanup/`.

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promoted from `m4` into `m0` alongside the other unclaimed `0.6.0` breaking-wave quests (`monomorphic-hmac-hkdf-pbkdf2`, `monomorphic-ecdsa`, `rsa-public-key-floor-and-pss-any-salt`) so this closing sweep gates `rind` `0.6.0` without starving behind `m1`/`m2` (compatible follow-ups after `0.6.0` ship on `0.6.x` per `docs/stability.md`, with `0.7.0` as the next minor release line and no `1.0.0` planned yet). Claimed PRs `#3152`, `#3171`, and `#3238` remain at their `m1`/`m4` paths under `## Waiting`.

Closing verification once all required quests and waiting PRs land:

- Grep the workspace (`rind/`, kept adapters, `rind-bench/`, `fuzz/`, `proofs/`, `site/`, `quest/`, and root docs) for stale references to the old signatures and removed types, fixing any leftovers (and remove `quest/m4/api-cleanup/README.md` if empty once `#3171` and `#3238` land).
- Update `.release-plz.toml`'s hand-written `"### Migrating from 0.5"` notes for `rind` `0.6.0` so they match the final monomorphic/RSA API (replacing stale static ECDSA algorithm / `Error::Unsupported` / agreement `==` items and adding typed `digest`/`hmac`/`hkdf`/`pbkdf2`/`ecdsa`/`agreement` and RSA 2048-bit floor / `verify::legacy` migration notes).
- Confirm `docs/architecture.md` and `docs/stability.md`'s `## Before 1.0` checklist and links reflect the settled API shape (updating any link to `verify-pre-1-0-api.md` or retired `quest/m4/api-cleanup/README.md`) and that `docs/migrating/guide.md` maps every changed item accurately.
- Run `just ci --all`, `admin/prove`, and `quest check`.

## Waiting

- kixel-ai/rind: [PR #3152](https://github.com/kixel-ai/rind/pull/3152) ([monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md)), [PR #3171](https://github.com/kixel-ai/rind/pull/3171) ([rsa-key-floors-and-oid-separation](/quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md)), and [PR #3238](https://github.com/kixel-ai/rind/pull/3238) ([monomorphic-agreement](/quest/m4/api-cleanup/monomorphic-agreement.md)) land on `main` (their quests remain at their claimed `m1`/`m4` paths while those PRs are open). Check: `test ! -e quest/m1/foundations/monomorphic-digest.md && test ! -e quest/m4/api-cleanup/rsa-key-floors-and-oid-separation.md && test ! -e quest/m4/api-cleanup/monomorphic-agreement.md`.

## Required

- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m0/monomorphic-hmac-hkdf-pbkdf2.md) - promoted to `m0` as part of the `0.6.0` breaking API wave (also closes `#3157` and retires `HmacDispatch`)
- [Monomorphic typed ECDSA API with compile-time digest hash matching](/quest/m0/monomorphic-ecdsa.md) - promoted to `m0` as part of the `0.6.0` breaking API wave (retires `EcdsaDispatch` and `AnyKey`)
- [Enforce 2048-bit floor on rsa::PublicKey and move PSS_*_ANY_SALT to verify::legacy](/quest/m0/rsa-public-key-floor-and-pss-any-salt.md) - promoted to `m0` as part of the `0.6.0` breaking API wave

## Related

- [Clean up rind's pre-1.0 public API for safety, footprint, and consistency](/quest/m4/api-cleanup/README.md) - holds the two remaining claimed `m4` API cleanup PRs (`#3171`, `#3238`)
- [Gate and ship rind 0.6.0 as the settled pre-1.0 API release](/quest/m0/unwedge-rind-0-6-0-release.md) - held on this sweep so `0.6.0` ships the settled API
- [Refresh the benchmark report before rind 0.6.0](/quest/m0/bench-report-refresh.md) - waits on this sweep so `0.6.0` benchmarks measure the final code
