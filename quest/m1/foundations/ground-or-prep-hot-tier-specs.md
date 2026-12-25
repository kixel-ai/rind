# [M] Ground or prep remaining hot-tier specs (#2608, #2609, #2610) and ReuseCache for sign-off

## Goal

Close every remaining hot-tier `SPECS_AWAITING_GROUNDING` and unreviewed-contract gap so no hot-tier primitive outside `Rind.Der` and `Rind.MlDsaSpec` lacks a clear `✓` path:
1. Ground against audited upstream specs listed in `AGENTS.md` (HACL*, AFP SEC 1, SymCrypt, Vale, or `aws-lc-verification`'s audited Cryptol subset—never Galois `cryptol-specs` outside what `aws-lc-verification` proves, per [spec-grounding](/quest/m2/tcb/spec-grounding/README.md))—or, where no audited upstream spec exists and the definition is a tiny wrapper under `CATEGORIES["tiny-spec"].lines` (100 LOC), prepare `admin/foundation-sources.toml` citations so `@kixelated` can sign it incrementally in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)—every item in [kixel-ai/rind#2608](https://github.com/kixel-ai/rind/issues/2608), [#2609](https://github.com/kixel-ai/rind/issues/2609), and [#2610](https://github.com/kixel-ai/rind/issues/2610), plus RFC 9001 header masks (`aesHeaderMask`, `headerProtectionMask`), XChaCha (`hchacha20`, `xchacha` over HACL*), RFC 8017 (`RsaCrt`, PKCS#1 v1.5, OAEP), and PBKDF2 (`rind.spec.pbkdf2`).
2. Add `Rind.ReuseCache TypesExternal` (97 LOC, checked against the Rust under C11 by `admin/loom`'s bounded concurrency scenarios) to `admin/lean-reviewed` and `admin/foundation-sources.toml` so `@kixelated` can explicitly review and sign its `Contract`, unblocking the 23 P-256, P-384, P-521, and ML-DSA rows it currently holds at `?`.

Non-goals: grounding or signing `Rind.Der.*` (excluded from signing; tracked in [der-spec-grounding](/quest/m1/der-spec-grounding.md)), grounding `Rind.MlDsaSpec` (353 LOC; tracked in [mldsa-cold-tiers](/quest/m3/verified/mldsa-cold-tiers.md)), or signing anything on an agent's own judgment (actual `HUMAN_REVIEWED_FOUNDATIONS` entries stay in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ schedule `#2608`, `#2609`, `#2610`, tiny hot-tier specs (including XChaCha and RFC 9001 header masks), and `ReuseCache/TypesExternal.lean` in `m1` and unblock incremental signing in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md) right away via [PR #2702](https://github.com/kixel-ai/rind/pull/2702) (rejected: leaving `#2608`/`#2609`/`#2610` in `m2` and `ReuseCache` untracked).

- **Ground first where an audited upstream spec exists (zero new human-reviewed tiny specs):**
  - **#2608 (SEC 1 / X9.62)**: confirm what `P256Hacl` and `NistAfp` already grounded, leaving only `x962Hybrid` (10-line X9.62 hybrid encoding check) to prep as `tiny-spec` (and decouple from raw ECDH in [decouple-clean-theorems](/quest/m1/foundations/decouple-clean-theorems.md)).
  - **#2609 (HPKE)**: build on in-flight [PR #2749](https://github.com/kixel-ai/rind/pull/2749) (grounding DHKEM P-256/X25519 in HACL*'s `Spec.Agile.HPKE`); prep only the remaining tiny RFC 9180 / `draft-ietf-hpke-pq` glue (`ExportOnly`, labeled SHAKE256 seed derivation, remaining suite IDs) in `admin/foundation-sources.toml`.
  - **#2610 (ML-KEM / ML-DSA / RSA CRT)**: remove or prove equal to `Rind.SymCrypt.MlKem` any redundant ML-KEM wrappers still listed in `SPECS_AWAITING_GROUNDING`, and prep `Rind.RsaCrt:CrtRelations` (RFC 8017 §3.2) plus `Rind.Rsa` / `Rind.Exec.Rsa` (RSASSA-PKCS1-v1_5 and RSAES-OAEP) in `admin/foundation-sources.toml` (checking each closure fits within `CATEGORIES["tiny-spec"].lines` = 100 LOC, splitting helper lemmas out of spec declarations where needed).
- **Tiny specs over HACL* / Vale**:
  - Prep `Rind.Exec.ChaCha` (`headerProtectionMask`, `hchacha20`, `xchacha` — each a few lines over HACL*'s RFC 8439), `Rind.Exec.Aes` (`aesHeaderMask`), and `Rind.Exec.HashSpec` (`pbkdf2` over HACL*'s HMAC) in `admin/foundation-sources.toml` with exact RFC section links so `just foundations` surfaces them cleanly for [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md).
- **`Rind.ReuseCache.TypesExternal` (23 blocked rows)**:
  - Add `TypesExternal` to `Rind.ReuseCache` in `admin/lean-reviewed` (via bot PR for `@kixelated`'s CODEOWNERS approval) and cite `rind/src/low/generic/reuse_cache.rs` + `admin/loom` in `admin/foundation-sources.toml`, ensuring `ReuseCache`'s 97-LOC contract stays under `CATEGORIES["core-or-shim"].lines` (150 LOC) and `just foundations` lists it for `@kixelated`'s signature.
- **Validation**:
  - Run `just prove lean --changed`, `python3 admin/foundation_sources.py check`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Closes

- [#2608](https://github.com/kixel-ai/rind/issues/2608)
- [#2609](https://github.com/kixel-ai/rind/issues/2609)
- [#2610](https://github.com/kixel-ai/rind/issues/2610)

## Related

- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the prepared `tiny-spec` and `ReuseCache` entries incrementally
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - stops `xchacha` and `x962Hybrid` from tainting unrelated rows
- [Remaining AES mode specs are proven equal to audited ones](/quest/m2/tcb/spec-grounding/aes-modes.md) - continues to track non-tiny AES mode specs waiting upstream
