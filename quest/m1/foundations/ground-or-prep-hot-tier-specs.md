# [M] Ground or prep remaining hot-tier specs and ReuseCache for sign-off

## Goal

Close every remaining hot-tier `SPECS_AWAITING_GROUNDING` and unreviewed-contract gap so no hot-tier primitive outside `Rind.Der` and `Rind.MlDsaSpec` lacks a clear `✓` path:
1. Ground against audited upstream specs listed in `AGENTS.md` (HACL*, AFP SEC 1, SymCrypt, Vale, or `aws-lc-verification`'s audited Cryptol subset—never Galois `cryptol-specs` outside what `aws-lc-verification` proves, per [spec-grounding](/quest/m2/tcb/spec-grounding/README.md))—or, where no audited upstream spec exists and the definition is a tiny wrapper under `CATEGORIES["tiny-spec"].lines` (100 LOC), prepare `admin/foundation-sources.toml` citations so `@kixelated` can sign it incrementally in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)—RFC 9001 header masks (`aesHeaderMask`, `headerProtectionMask`), XChaCha (`hchacha20`, `xchacha` over HACL*), RFC 8017 (PKCS#1 v1.5, OAEP), PBKDF2 (`rind.spec.pbkdf2`), and the definitions [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) and [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) ask the maintainer to sign.
2. Add `Rind.ReuseCache TypesExternal` (97 LOC, checked against the Rust under C11 by `admin/loom`'s bounded concurrency scenarios) to `admin/lean-reviewed` and `admin/foundation-sources.toml` so `@kixelated` can explicitly review and sign its `Contract`, unblocking the 23 P-256, P-384, P-521, and ML-DSA rows it currently holds at `?`.

Non-goals: grounding P-256 and X25519 HPKE in HACL* ([hpke-hacl](/quest/m1/foundations/hpke-hacl.md)), grounding or signing `Rind.Der.*` (excluded from signing; tracked in [spec-grounding](/quest/m2/tcb/spec-grounding/README.md) via `SPECS_AWAITING_GROUNDING`), grounding `Rind.MlDsaSpec` (353 LOC; tracked in [mldsa-cold-tiers](/quest/m3/verified/mldsa-cold-tiers.md)), or signing anything on an agent's own judgment (actual `HUMAN_REVIEWED_FOUNDATIONS` entries stay in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md)).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit): ✅ schedule `#2608`, `#2609`, `#2610`, tiny hot-tier specs (including XChaCha and RFC 9001 header masks), and `ReuseCache/TypesExternal.lean` in `m1` and unblock incremental signing in [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md) right away via [PR #2702](https://github.com/kixel-ai/rind/pull/2702) (rejected: leaving `#2608`/`#2609`/`#2610` in `m2` and `ReuseCache` untracked).

Narrowed 2026-12-25: after the maintainer's `/quest-import` decisions on them, `#2608`, `#2609`, and `#2610` have their own quests, kept in `m1` as decided above: [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md), [hpke-hacl](/quest/m1/foundations/hpke-hacl.md), and [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md). This quest prepares what the first and last ask the maintainer to sign, since they wait on the maintainer and this one does not.

- **RFC 8017**: prep `Rind.Rsa` / `Rind.Exec.Rsa` (RSASSA-PKCS1-v1_5 and RSAES-OAEP) in `admin/foundation-sources.toml`, checking each closure fits within `CATEGORIES["tiny-spec"].lines` = 100 LOC and splitting helper lemmas out of spec declarations where needed.
- **`CrtRelations`, `x962Hybrid`, and HPKE**: add the sources and open the bot PRs that [crt-and-x962-hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) and [hpke-tiny-spec](/quest/m1/foundations/hpke-tiny-spec.md) describe, after restating `transcript`, `seedBytes`, and `ExportOnly` as the latter says so they fit the cap.
- **Tiny specs over HACL* / Vale**:
  - Prep `Rind.Exec.ChaCha` (`headerProtectionMask`, `hchacha20`, `xchacha` — each a few lines over HACL*'s RFC 8439), `Rind.Exec.Aes` (`aesHeaderMask`), and `Rind.Exec.HashSpec` (`pbkdf2` over HACL*'s HMAC) in `admin/foundation-sources.toml` with exact RFC section links so `just foundations` surfaces them cleanly for [maintainer-review-tiny-foundations](/quest/m1/foundations/maintainer-review-tiny-foundations.md).
- **`Rind.ReuseCache.TypesExternal` (23 blocked rows)**:
  - Add `TypesExternal` to `Rind.ReuseCache` in `admin/lean-reviewed` (via bot PR for `@kixelated`'s CODEOWNERS approval) and cite `rind/src/low/generic/reuse_cache.rs` + `admin/loom` in `admin/foundation-sources.toml`, ensuring `ReuseCache`'s 97-LOC contract stays under `CATEGORIES["core-or-shim"].lines` (150 LOC) and `just foundations` lists it for `@kixelated`'s signature.
- **Validation**:
  - Run `just prove lean --changed`, `python3 admin/foundation_sources.py check`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Maintainer reviews and hash-pins the remaining foundations wave](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs the prepared `tiny-spec` and `ReuseCache` entries incrementally
- [Decouple cross-tier and cross-algorithm theorem tainting](/quest/m1/foundations/decouple-clean-theorems.md) - stops `xchacha` and `x962Hybrid` from tainting unrelated rows
- [Remaining AES mode specs are proven equal to audited ones](/quest/m2/tcb/spec-grounding/aes-modes.md) - continues to track non-tiny AES mode specs waiting upstream
- [Maintainer signs CrtRelations and x962Hybrid](/quest/m1/foundations/crt-and-x962-hybrid.md) - signs `CrtRelations` and `x962Hybrid` as `tiny-spec`
- [Wire published P-256 and X25519 HPKE rows onto HACL*-grounded theorems](/quest/m1/foundations/hpke-hacl.md) - wires published P-256/X25519 HPKE rows onto HACL*'s `Spec.Agile.HPKE`
- [Maintainer signs remaining short HPKE spec definitions](/quest/m1/foundations/hpke-tiny-spec.md) - signs the remaining non-HACL* short HPKE spec definitions
