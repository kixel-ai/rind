# [M] Encode repository hygiene, license, and marketing rules mechanically

## Goal

Encode five currently prose-only rules in `just ci` (`site`, `audit`, `license`, `versions`/`deny`) without touching `.github/CODEOWNERS`-protected proof-trust files: (1) full-site and `README.md` marketing ban on LLM-generated project names (`verified-garbage`, `BAIF`, `Beneficial AI`), (2) generalized upstream license/SPDX scanning across all upstreams in `admin/upstream-licenses.toml` plus Graviola attribution, (3) bidirectional `UPSTREAM.md` workaround and repo-path validation, (4) dead shipped-version detection in `.release-plz.toml` plus a non-dev `aws-lc-rs`/`ring` dependency ban on published crates, and (5) backticked repo-path validation across kept docs.

Non-goals: editing `.github/CODEOWNERS`-owned files ([foundation-single-source-and-ratchet](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md)), changing Rust Clippy lints ([clippy-allow-attributes](/quest/m4/clippy-allow-attributes.md)), or adding workflow dispatch guards ([workflow-dispatch-filter-guard](/quest/m0/prose-diet/workflow-dispatch-filter-guard.md)).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ adopt all 7 lightweight mechanical checks; this quest implements the 5 non-CODEOWNERS checks so they land immediately without waiting on CODEOWNERS review (rejected: dropping doc-hygiene checks #4/#5/#7; dropping all checks).

Implementation scope:

1. **Full marketing-copy ban on LLM-generated proof projects (`AGENTS.md:21`):**
   - Fix `site/src/lib/verified.ts:55` so repository proof links ending in `.md` (with or without a `#fragment`, specifically `curve25519-dalek.md#curve25519-daleks-proofs`) display their file basename (`curve25519-dalek.md`, matching `.lean` links and the comment above line 55) rather than rendering raw `benchmarks/verified.toml` technical provenance prose (which names `BAIF`) onto `/verified.{html,md}`—eliminating the sole leak on the built site without editing CODEOWNERS-protected `benchmarks/verified.toml`.
   - Extend `site/scripts/check.ts` beyond `/rigor.{html,md}` to scan every built `site/dist/**/*.{html,md}` page (with zero page exemptions) for `/verified-garbage|\bBAIF\b|Beneficial AI/i`.
   - Add the same regex check on `README.md` in `admin/audit`.
2. **Generalize `admin/check-upstream-license` beyond HACL\* (follows PR [#2767](https://github.com/kixel-ai/rind/pull/2767)):**
   - Keep and extend `imported = [...]` directory globs in `admin/upstream-licenses.toml` so every imported/vendored output directory is covered.
   - Generalize `admin/check-upstream-license` to catch **evidence of copied, transliterated, or ported upstream code** across tracked `proofs/**/*.lean` and `rind/src/**/*.rs` without flagging rind-authored files that merely cite an upstream theorem, spec, or blob URL (such as the 44+ `proofs/Rind/` files citing `s2n-bignum` theorem URLs):
     - Flag any tracked file under `proofs/` or `rind/src/` carrying an upstream `Copyright` line or a narrower `SPDX-License-Identifier:` (such as `BSD-3-Clause`, `BSD-3-Clause-Clear`, `ISC`, `MIT`, or `Apache-2.0` alone) that is not registered in `admin/upstream-licenses.toml`.
     - Extend `hacl_transliterations()` beyond HACL\* to match explicit copy/transliteration/port provenance markers (`transliterat`, `translated from`, `ported from`, `structured copy`, `derived from`) paired with an upstream project name (SymCrypt, AFP `Crypto_Standards`/`SEC1v2_0`, `cryptol-specs`, Vale, `s2n-bignum`, `mlkem-native`, OpenSSL, BoringSSL, aws-lc), explicitly exempting pure theorem/spec citations.
   - Add a `git diff` guard (or `admin/check-upstream-license` pass) rejecting deletion of `Written for Graviola by` attribution headers on existing files.
   - Fix any real missing notices uncovered across `proofs/` and `rind/src/`, and add regression tests in `admin/check-upstream-license-test` (including a negative test confirming a pure `s2n-bignum` theorem-URL citation passes).
3. **Bidirectional `UPSTREAM.md` workaround & path checker (`admin/check-upstream-refs`):**
   - Add `admin/check-upstream-refs` (wired into `quest.toml`'s `audit` task and `sh/dispatch.sh`):
     - Every `UPSTREAM.md, "<heading>"` (or `UPSTREAM.md#<slug>`) code/workflow/script comment must match an existing `### <heading>` in `UPSTREAM.md`.
     - Every `###` entry in `UPSTREAM.md` with `- **Workaround:**` must be cited by at least one non-Markdown file (unless explicitly tagged `manual` / policy-only).
     - Every repo-relative backticked path in `UPSTREAM.md` must resolve to an existing file (fixing the ~25 shorthand paths like `mid/p384.rs` and the 3 currently uncited entries: ARMv6 valgrind barrier, s2n-bignum ML-DSA disjoint inputs, and `release-plz` digest).
   - Include self-tests covering broken heading refs, orphaned workarounds, and missing paths.
4. **Dead `.release-plz.toml` blocks & non-dev `aws-lc-rs`/`ring` dependency ban:**
   - In `sh/adapter-versions.sh` (or a dedicated check under `quest.toml`'s `[tests.versions]` task, adding `.release-plz.toml` to its `paths`), parse `package == "<pkg>" and version == "<ver>"` conditionals in `.release-plz.toml` and fail only when `<ver>` is **strictly less than** `<pkg>`'s current workspace version in `Cargo.toml` (semver comparison)—catching `.release-plz.toml`'s dead `0.5.0` block immediately (`0.5.0 < 0.6.0`), keeping `main` and the merge queue green right after a release publishes (`0.7.0 == 0.7.0`), and prompting cleanup on `main` only when the next release PR bumps past that version (`0.7.0 < 0.7.1`) with no git-tag or `fetch-depth: 0` dependency. Remove `.release-plz.toml`'s dead `0.5.0` block if still present.
   - In `versions` or `deny` (`deny.toml` / `cargo metadata` check), assert that `aws-lc-rs`, `aws-lc-sys`, `aws-lc-fips-sys`, and `ring` never appear in normal or build dependencies of any published workspace crate (`publish == null` or `["crates-io"]`).
5. **Backticked repo-path checker for docs (`admin/audit`):**
   - Add a pass in `admin/audit` checking that backticked repo paths (`rind/...`, `admin/...`, `sh/...`, `docs/...`, `proofs/...`, `Rind/.../*.lean`) in `AGENTS.md`, `CONTRIBUTING.md`, `docs/*.md`, `docs/audit/*.md`, and `proofs/docs/*.md` resolve to tracked files, `admin/lean-copies` outputs, or generated Aeneas translations (`Types.lean`/`Funs.lean`), ignoring glob/placeholder patterns (`*`, `{`, `<`). Add unit tests in `admin/audit-test`.
6. **Verify:** run `just ci` (`audit`, `license`, `versions`, `deny`, `site`, `shell`).

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - removes the prose rules these checks replace
- [Prune write-only proof catalogs and stale proof docs](/quest/m0/prose-diet/prune-proof-docs.md) - removes stale `proofs/docs/` paths
- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - sibling CODEOWNERS-owned mechanical checks
