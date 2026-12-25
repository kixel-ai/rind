# [M] Prune write-only proof catalogs and stale proof docs

## Goal

Delete the 23 write-only `proofs/docs/` catalog files (~395 KB / ~99k tokens) that restate Lean modules, theorem names, and instruction opcodes—ending 9–12-file Markdown churn on every proof PR—while keeping and trimming the 10 TCB/workflow/audit-scope docs (`trust-base.md`, `ledger.md`, `curve25519-dalek.md`, `release-rust.md`, `hol-light.md`, `vg.md`, `aarch64-sail.md`, `hand-models.md`, `spec-tests.md`, and `panic-freedom.md`) of hardcoded opcode lists, size/line counts, and dead citations.

Non-goals: modifying any `.lean` or `.ml` proof file, editing `.github/CODEOWNERS`-protected files such as `proofs/Foundations/Isa/README.md` ([foundation-single-source-and-ratchet](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md)), changing `proofs/ledger/*.md` generation (`admin/ledger`), or altering Lean cache keys (`admin/proof-docs-test`).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` prose-diet audit): ✅ delete the per-algorithm/per-arch catalogs plus `layout.md`, `assembly.md`, and `generated-axioms.md`, and keep only the TCB/workflow/audit-scope docs trimmed of opcode/count tables (rejected: keeping per-algorithm files as <=40-line stubs; fixing broken citations only). `panic-freedom.md` (113 lines) is retained because `docs/audit/overview.md` cites it as the per-target entry-point scope boundary for the threat model's "never a panic" claim until [expect-guard](/quest/m2/tcb/panic-freedom/expect-guard.md) generates a machine-checked manifest.

Implementation scope:

1. **Delete 23 `proofs/docs/` files** (skipping any already removed by in-flight PRs such as Argon2id/SLH-DSA):
   - 20 per-algorithm/per-arch catalogs: `aes.md`, `aes-gcm.md`, `argon2.md`, `assembly-aarch64.md`, `assembly-x86_64.md`, `chacha20.md`, `curve25519.md`, `hashes.md`, `hol-light-armv7.md`, `hol-light-x86_64.md`, `hpke.md`, `mcu.md`, `mldsa.md`, `mlkem.md`, `nist.md`, `portable.md`, `rsa.md`, `sha3.md`, `slhdsa.md`, `xwing.md`.
   - 3 code-mirror docs: `layout.md` (churned 9× in 60 commits), `assembly.md` (restates `RindIsa/*.lean` opcodes; fold a concise ~5-line summary of Rind's `RindIsa` extensions and inline-assembly CT proofs into `vg.md#proofs-using-vgs-specs-and-models`), and `generated-axioms.md` (23 KB prose transcription of `admin/hol-axioms*`; fold a ~15-line TCB boundary note into `hol-light.md` if needed).
   - Also fold the concise ~15-line `"The AVX-IFMA re-encoding"` TCB/simulation note from `assembly-x86_64.md` into `vg.md` (as `### The AVX-IFMA re-encoding`) so the `?` mark justification for the re-encoded AVX-IFMA routines stays documented.
2. **Trim the 10 kept `proofs/docs/` files (without touching CODEOWNERS-protected `proofs/Foundations/`):**
   - Keep `trust-base.md`, `ledger.md`, `curve25519-dalek.md`, `release-rust.md`, `hol-light.md`, `vg.md`, `aarch64-sail.md`, `hand-models.md`, `spec-tests.md`, and `panic-freedom.md` (preserving every heading checked by `admin/ledger` and `site/scripts/check.ts`: `trust-base.md#trust-base`, `ledger.md#tcb--axiom-ledger`, `curve25519-dalek.md#curve25519-daleks-proofs`, plus `panic-freedom.md#panic-freedom`).
   - In `aarch64-sail.md`, delete the three opcode-enumeration bullet lists (`pilot`, `rindPilot`, `framePilot`) under `### The AArch64 Sail pilot` while keeping the intro paragraph and `Block.lean`/`Inputs.lean` architecture prose.
   - In `release-rust.md`, **keep** the proof assumptions/scope-limits paragraph preceding `### Calibration`; delete the point-in-time desktop timing/line-count `### Calibration` section (and remove the stale `#calibration` link and `885` line-count sentence in `docs/audit/overview.md` in the same PR so no broken anchor occurs); delete the 68-row `| Type | Entry | x86_64 | aarch64 |` table under `## Release drop glue` (whose sizes duplicate `proofs/verified-garbage/RindIsa/Drop.lean`) and remove the `DOC` / `tabled()` table-writing code from `admin/drop-listings` (updating `admin/drop-listings-test` accordingly).
   - In `ledger.md`, drop the hardcoded `68` / `8` / `20` drop and accessor counts in the TCB table.
   - In `spec-tests.md`, delete the dead `Rind/SpecTest/Upstream.lean` reference (deleted in PR [#2310](https://github.com/kixel-ai/rind/pull/2310)).
   - Check and update every internal cross-link among the 10 kept files that pointed to any of the 23 deleted files (e.g., `trust-base.md` and `ledger.md` links to `generated-axioms.md`).
3. **Update `proofs/README.md` and all external references:**
   - Replace the 23 deleted table rows in `proofs/README.md` with a concise ~20-line top-level directory map (`Rind/`, `Rind/<Arch>/`, `verified-garbage/`, `hol-light/`, `Foundations/`, `ledger/`).
   - Update every external reference to the deleted docs:
     - `ALGORITHMS.md`: `:257` (`proofs/docs/mcu.md#32-bit-microcontrollers` → `proofs/Rind/Mcu/`), `:917` and `:921` (`proofs/docs/assembly.md#rinds-own-proofs-on-vgs-models` → `proofs/docs/vg.md#proofs-using-vgs-specs-and-models`), `:1247` (`proofs/docs/assembly-x86_64.md`, `"The AVX-IFMA re-encoding"` → `proofs/docs/vg.md#the-avx-ifma-re-encoding`), and `admin/sources.toml:619` + regenerated `ALGORITHMS.md:825` (`proofs/docs/rsa.md` → `proofs/README.md`).
     - `TESTING.md:642` (if `TESTING.md` has not yet been deleted by [drop-testing-mirror](/quest/m0/ci-diet/drop-testing-mirror.md)): point the AVX-IFMA re-encoding citation to `proofs/docs/vg.md#the-avx-ifma-re-encoding`.
     - `docs/audit/scope.md:81` (`proofs/docs/layout.md#layout` → `proofs/README.md`), `docs/hol-light-replay.md:158` (`proofs/docs/generated-axioms.md#generated-axioms` → `proofs/docs/hol-light.md`), and `admin/audit-scope:56` comment (`proofs/docs/layout.md` → `proofs/README.md`).
     - Active quest references (`quest/m1/foundations/mldsa-real-params-proofs.md`, `quest/m2/verified/axiom-generation/armv7-ghash-chacha20-poly1305.md`, `quest/m3/verified/aes-portable.md`, `quest/m3/verified/gcm-sealer.md`, `quest/m3/verified/mldsa-cold-tiers.md`) pointing to deleted `proofs/docs/*.md` files.
   - Verify `admin/proof-docs-test` still passes cleanly (it regex-matches remaining `proofs/docs/*.md` files out of Lean's cache key).
4. **Verify:** run `just ci` (`audit`, `bench`, `ledger`, `site`, `quest`, `drop-listings`) and confirm zero broken links in `site/` or Markdown docs.

## Related

- [Slim root agent prose and fix verified stale doc claims](/quest/m0/prose-diet/core-prose-and-stale-fixes.md) - sibling prose cleanup outside `proofs/docs/`
- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - owns CODEOWNERS-protected `proofs/Foundations/Isa/README.md` count trimming
- [Encode repository hygiene, license, and marketing rules mechanically](/quest/m0/prose-diet/repo-hygiene-lints.md) - adds backticked repo-path validation across kept docs
- [Automated attribute-parsing guard checks translated clippy panic-expects against Lean PanicFree statements](/quest/m2/tcb/panic-freedom/expect-guard.md) - replaces manual `panic-freedom.md` tracking with a machine-checked manifest
