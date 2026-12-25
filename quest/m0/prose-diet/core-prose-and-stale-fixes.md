# [M] Slim root agent prose and fix verified stale doc claims

## Goal

Cut duplicated foundation, review, queue, and layering prose out of `AGENTS.md`, `CONTRIBUTING.md`, `REVIEW.md`, and `docs/architecture.md`; drop the unenforced conventional-commit prefix rule while keeping `!` breaking markers; fix every verified factual contradiction in migration, upstream, and audit docs; and delete stale maintainer stubs (`docs/audit/funding.md`, `admin/upstream-report-drafts.md`) and the dead `0.5.0` block in `.release-plz.toml`.

Non-goals: changing `.github/CODEOWNERS`-owned files (`admin/lean_foundations.py`, `admin/ledger`, `benchmarks/verified.toml`), deleting `TESTING.md` ([drop-testing-mirror](/quest/m0/ci-diet/drop-testing-mirror.md)), removing `dev-shell-exec` ([kixel-ai/rind#2843](https://github.com/kixel-ai/rind/issues/2843)), updating `docs/architecture.md`'s `cipher` bullet ([adapter-zeroing-and-ct-doc-sync](/quest/m2/adapter-zeroing-and-ct-doc-sync.md)), or changing `proofs/docs/`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit):
- ✅ Aggressive single-source cut of `AGENTS.md`, `REVIEW.md`, and `CONTRIBUTING.md`, and drop the unenforced conventional-commit prefix rule (`CONTRIBUTING.md:325`, ignored by 18% of recent commits while `.release-plz.toml` accepts freeform subjects and `sh/semver.sh` checks only `!`) (rejected: mechanically enforcing conventional-commit prefixes; fixing stale claims only).
- ✅ Delete `docs/audit/scope.md`'s 673-commit-stale static line-count table (directing auditors to `admin/audit-scope table`), `docs/audit/funding.md`, and `admin/upstream-report-drafts.md` (rejected: auto-checking `scope.md`'s table; keeping `funding.md` and `upstream-report-drafts.md`).

Implementation scope:

1. **Rewrite `AGENTS.md` (~50% cut, preserving `# Required` and `# Development` anchors linked across the repo):**
   - Keep irreducible judgment calls under `# Required` (with `## Security & API` and `## Formal Verification & TCB` subheadings) and `# Development`.
   - Delete the duplicated 13-foundation enumeration, `AesGcmModel`/`Simd`/`Neon` (`Neon.lean` was deleted in PR [#2539](https://github.com/kixel-ai/rind/pull/2539)), `Rind.Der.FunsExternal` sub-rules, and line 26's restatement of lines 12–15; point directly to `admin/lean_foundations.py`, `.github/CODEOWNERS`, and `proofs/docs/trust-base.md`.
   - Clarify line 9 (panic lints enforce non-panicking code in `rind` and non-`rind-ring` adapters, keeping the concise `#[expect(lint, reason = "...")]` note until [clippy-allow-attributes](/quest/m4/clippy-allow-attributes.md) enforces it mechanically; `rind-aws-lc-rs` intentionally panics wherever `aws-lc-rs` does) and line 10 (secret-handling paths need CT coverage via `admin/ctgrind`, `admin/ct-sde`, `admin/ct-qemu`, `admin/ct-binsec`, or an audited-ISA CT proof—not `ctgrind` alone).
2. **Trim `REVIEW.md` and `CONTRIBUTING.md` (preserving `# Building and testing`, `## Benchmark proof marks`, `## Signed foundations`, `## Windows`, `# PRs`, `# Upstream`, `# Releases` anchors):**
   - Slim `REVIEW.md` to the adversarial stance ("Assume a secret leaks and hostile input breaks it until the diff shows otherwise"), a pointer to `AGENTS.md#required` + `.claude/rules/adapters.md`, and the Dependabot lockfile/cooldown isolation checklist (dropping hardcoded `7 days` and duplicated rules).
   - Slim `CONTRIBUTING.md`: replace repeated proof-mark and signed-foundation policy essays (`CONTRIBUTING.md:125-287`) with concise runnable operator workflows (`just prove lean --changed`, `just foundations`, `--reach`, `--merge`, `--foundations`) pointing to `admin/lean_foundations.py`; replace per-task merge-queue narration (`CONTRIBUTING.md:347-354`) with a pointer to `quest.toml` and `just ci-select`; fix line 346 to name `bench`, `ctgrind`, `prove`, and `fuzz` dispatches consistently; drop line 325's conventional-commit prefix rule while keeping `!` breaking-change markers for `sh/semver.sh`.
   - Slim `docs/architecture.md`'s duplicated `low`/`mid`/`high` layering and `target_arch`-only-in-`low` enforcement prose to a concise pointer to `admin/structure` while **keeping** the `rind/build.rs` backend-selection summary (`rind_backend`, `low::portable`, and the `arm` backend) intact.
3. **Fix verified stale claims & delete stale stubs:**
   - Remove the stale `rind-aws-lc-rs 1.0.3` lacks `tls_prf` warnings from `docs/migrating/agent-playbook.md:70-74`, `docs/migrating/guide.md:504-506`, and `rind-aws-lc-rs/README.md:34-36` (`rind-aws-lc-rs-v1.0.4` shipped `pub mod tls_prf` in PR [#1404](https://github.com/kixel-ai/rind/pull/1404)).
   - Fix `UPSTREAM.md:62` (`rind/src/lib.rs` → `rind/src/low/portable/mod.rs`, moved in PR [#2746](https://github.com/kixel-ai/rind/pull/2746)).
   - Deduplicate the per-routine assembly status prose across `docs/audit/overview.md` and `docs/audit/scope.md` by pointing to `ALGORITHMS.md` and `benchmarks/verified.toml` (leaving `overview.md`'s `#calibration` sentence to [prune-proof-docs](/quest/m0/prose-diet/prune-proof-docs.md) so the link and target change together).
   - In `docs/audit/scope.md`'s `### Inventory` section, delete the static `**Phase 1: the audit's first engagement**` and `**Phase 2: follow-on**` line-count tables and the stale `b240e961` snapshot sentence (directing auditors to run `admin/audit-scope table`), while **keeping** the prose explaining `admin/audit-scope table`/`files`, which imported and structured-copy assembly is hand-written vs generated, and the `proofs/allowed-axioms.jsonl` / `ledger.md` paragraph; also delete the false `"curve25519-dalek's AVX2 backend"` hand-port claim in `docs/audit/scope.md`.
   - Delete `docs/audit/funding.md` (drop its mention in [bench-report-refresh](/quest/m5/bench-report-refresh.md)), delete `admin/upstream-report-drafts.md` (update [quest/m5/README.md](/quest/m5/README.md) to note the Nov 2026 drafts live in git history), and delete the dead `version == "0.5.0"` changelog block in `.release-plz.toml`.
4. **Verify:** run `just ci` (`audit`, `site`, `quest`, `bench`, `ledger`) and confirm zero broken links or anchors.

## Related

- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - owns the CODEOWNERS-protected `admin/lean_foundations.py` and `benchmarks/verified.toml` edits
- [Prune write-only proof catalogs and stale proof docs](/quest/m0/prose-diet/prune-proof-docs.md) - sibling prose cleanup under `proofs/docs/`
- [Encode repository hygiene, license, and marketing rules mechanically](/quest/m0/prose-diet/repo-hygiene-lints.md) - prevents stale `.release-plz.toml`, `UPSTREAM.md`, and doc paths from recurring
- [Replace TESTING.md mirror and admin/testing with a focused VG trace check](/quest/m0/ci-diet/drop-testing-mirror.md) - deletes `TESTING.md`
- [Enforce adapter KeyPair drop zeroing and sync CT/platform docs](/quest/m2/adapter-zeroing-and-ct-doc-sync.md) - updates `docs/architecture.md:50` (`AES-CBC`)
