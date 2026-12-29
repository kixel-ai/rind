# [XS] Maintainer reviews and hash-pins the remaining foundations wave

## Goal

Incrementally review and sign off in `HUMAN_REVIEWED_FOUNDATIONS` (via bot-opened PRs approved by `@kixelated` with no merge-queue App bypass, taking advantage of [PR #2702](https://github.com/kixel-ai/rind/pull/2702) allowing signatures before their `✓`s) the minimal retained non-upstream declarations reached by newly promotable hot-tier `✓` entries:
- Eligible tiny standard specs prepared by [rind#2831](https://github.com/kixel-ai/rind/pull/2831) (RFC 9001 5-byte AES/ChaCha header masks, XChaCha over HACL*, RFC 8017 PKCS#1 v1.5 / OAEP, PBKDF2) and `Rind.ReuseCache.TypesExternal` (34 lines without comments, `loom`-checked).
- [Aarch64 VPAES key predicates](/proofs/Rind/Aarch64/VpaesKeyIs.lean) `KeyIs` and `DecKeyIs`. Check them against the translated Rust constructors. They remain unsigned blockers pending this review per the [maintainer's decision](https://github.com/kixel-ai/rind/pull/2724#issuecomment-8112282901).
- The two collapsed audited ABI calling-convention rules (`SysV` on Kraken and `Aapcs64` on Sail, ~100 LOC each, plus their ~8-line generated `CallDesc` descriptors) once [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md), and [collapse-x86-64-abi-axioms](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) collapse them.
- Any remaining reached `api-policy` (`KeyOk`, `PrivKeyOk`), `routine-contract`, minimal retained `core-or-shim` (`Rind/Core.lean`), `transliterated-spec`, `quoted-upstream-axiom`, or `generated-hol-axiom` declarations, then refresh `benchmarks/lean-proofs.json` and `benchmarks/verified.toml`.

Non-goals: signing `CrtRelations` and `x962Hybrid` ([crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md)) or the short HPKE definitions ([hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md)), re-signing the five live `✓` entries already signed in [#3194](https://github.com/kixel-ai/rind/pull/3194), signing bespoke `*Binding.lean` files or `*Dispatch.lean` hand-models scheduled for deletion in `m1` ([generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), [enum-dispatch-retire-models](/quest/m1/foundations/enum-dispatch-retire-models.md), [monomorphic-aead](/quest/m1/foundations/monomorphic-aead.md), [monomorphic-digest](/quest/m1/foundations/monomorphic-digest.md), [monomorphic-hmac-hkdf-pbkdf2](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md)), or reviewing `Rind.Der`'s specs or ISA models, which remain mechanically grounded.

## Plan

Decided 2026-12-21 (maintainer, `/quest-plan` pre-announcement audit): ✅ only the maintainer signs entries in `HUMAN_REVIEWED_FOUNDATIONS`. A bot opens the signing PR so `@kixelated` can approve it on GitHub. The queue may never bypass that approval.

Decided 2026-12-23 (maintainer): ✅ add an eighth category, `quoted-upstream-axiom`, for the axioms that quote fiat-crypto's, Vale's, SAW's and NSym's theorems. `proofs/allowed-axioms.jsonl` pins each one's name and `admin/proof-quotes` checks its quote, so the signature covers how rind restated it. It must link the upstream theorem (rejected: widening `generated-hol-axiom`, whose statements `admin/hol-axioms` writes; exempting them as pinned quotes, which leaves nobody signing the hand-written restatement).

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ drop `quarantine-layout.md` file-renaming churn (relying on kernel-derived `just foundations` + checkmark-audit-pages so module paths never churn) and drop hard `## Required` gates here so `@kixelated` can sign prepared tiny specs and `Rind.ReuseCache.TypesExternal` incrementally now via [PR #2702](https://github.com/kixel-ai/rind/pull/2702), signing the two collapsed generic ABI axioms once `CallDesc` + Sail/Kraken collapse lands (rejected: holding all tiny-spec and `ReuseCache` signatures behind `quarantine-layout` and `generic-abi-descriptor`).

- Review `Rind.AesSbox` before listing it in `admin/lean-reviewed`. The portable AES-GCM and QUIC header-protection statements reach `bsByte`, which reads a byte from the eight bit planes of a round key.
- Sign in small incremental batches as items stabilize so nothing stalls on unrelated work:
  1. Prepared tiny specs (`headerProtectionMask`, `aesHeaderMask`, `hchacha20`/`xchacha`, PKCS#1 v1.5/OAEP, PBKDF2) and `Rind.ReuseCache.TypesExternal`, which [rind#2831](https://github.com/kixel-ai/rind/pull/2831) cited in `admin/foundation-sources.toml`, with their digests in its description.
  2. The minimal set of standard-library models `proofs/Rind/Core/` retains.
  3. The two collapsed audited ABI axioms (`aapcs64_call` over Sail, `sysv_x86_64_call.kraken` over Kraken) once [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md), and [collapse-x86-64-abi-axioms](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) finish (never sign bespoke `*Binding.lean` files or the 42 pre-collapse family axioms; an ABI axiom can be signed only once its type reaches audited ISA semantics alone).
  4. Curve25519's quoted fiat-crypto axioms: the 64-bit-limb ones in `Rind/Portable/Curve25519/{Fiat,FiatScalar}.lean`, and the 32-bit-limb ones in `Rind/Armv7/Curve25519/{Fiat,FiatScalar}.lean`, from which `admin/prove` makes the copies under `Portable/Edwards32` and `Mcu/Edwards`, with `Rind/Radix25519.lean`'s limb values. Nothing unaudited is left under the portable X25519 and Ed25519 entries but the signatures. armv7's own entries also wait on their HOL Light axioms, over rind's AArch32 model, too.
- Open bot-authored PRs adding `@kixelated`'s accepted entries and committed kernel-replay digests in `HUMAN_REVIEWED_FOUNDATIONS`, have `@kixelated` inspect each against its cited source and approve, and refresh `benchmarks/lean-proofs.json`, `benchmarks/verified.toml`, `docs/benchmarks.md`, and `benchmarks/report.json`.

## Waiting

- Maintainer (action): inspect each incremental batch (prepared tiny specs, `Rind.ReuseCache.TypesExternal`, collapsed `SysV`/`Aapcs64` audited ABI rules, and remaining reached API policies, routine contracts, retained `Core.lean`, and generated HOL / quoted upstream axioms) and approve their transitive-closure hashes in `HUMAN_REVIEWED_FOUNDATIONS` on bot-opened PRs. Check: `admin/ledger check` passes with the signed hashes.

## Related

- [Remaining AES mode specs are proven equal to audited ones](/quest/m2/tcb/spec-grounding/aes-modes.md) - owns SP 800-38A's CBC and CTR, which have no prepared citations
- [Delete dead AWAITING_HUMAN_REVIEW machinery and enforce cryptographic foundation signatures](/quest/m0/foundation-signature-gate.md) - replaces the bot-PR flow with offline cryptographic signing (`just sign-foundations`)
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - replaces bespoke `*Binding.lean` files with `CallDesc`
- [Collapse AArch64 per-family ABI axioms to one audited Sail axiom](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) - collapses AArch64 per-family ABI axioms down to one audited Sail rule
- [Collapse x86_64 per-family ABI axioms to one per audited ISA](/quest/m1/foundations/collapse-x86-64-abi-axioms.md) - collapses x86_64 per-family ABI axioms down to audited Kraken / ungrounded rules
- [Replace high-level fn-pointer dispatch and internal &dyn shims so Aeneas translates them](/quest/m1/foundations/enum-dispatch-retire-models.md) - eliminates asymmetric `*Dispatch.lean` models before signing
- [Monomorphic typed AEAD API, open nonces, vectored AAD, and RandomizedNonceKey](/quest/m1/foundations/monomorphic-aead.md) - eliminates `AeadDispatch` and `QuicDispatch` before signing
- [Monomorphic typed digest API and non-consuming fork_finish](/quest/m1/foundations/monomorphic-digest.md) - eliminates `DigestDispatch` and `DigestAlgorithm` before signing
- [Monomorphic typed HMAC, HKDF, and PBKDF2 APIs](/quest/m1/foundations/monomorphic-hmac-hkdf-pbkdf2.md) - eliminates `HmacDispatch` before signing
- [Prove every *Linked ABI constructor satisfiable](/quest/m1/foundations/abi-axiom-satisfiability.md) - ensures no ABI axiom constructor is vacuous
