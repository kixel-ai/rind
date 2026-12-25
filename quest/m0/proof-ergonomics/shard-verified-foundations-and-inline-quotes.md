# [M] Shard verified.toml and foundation registries and inline hand-model quotes

## Goal

Eliminate the remaining central proof-registry merge-conflict magnets left monolithic after [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) while preserving identical `@kixelated` `CODEOWNERS` protection and offline audit soundness:
1. Shard `benchmarks/verified.toml` (182 entries) into per-family files under `benchmarks/verified/<family>.toml` (e.g., `aes.toml`, `chacha.toml`, `rsa.toml`, `nist.toml`, `curve25519.toml`, `mlkem.toml`, `mldsa.toml`, `slhdsa.toml`, `hash.toml`, `hpke.toml`, `external.toml`), updating `.github/CODEOWNERS` to `/benchmarks/verified/`.
2. Shard `proofs/allowed-axioms.jsonl` into `proofs/allowed-axioms.d/<scope>.jsonl`, `admin/lean-reviewed` into `admin/foundations.d/reviewed/<family>.txt`, and `admin/lean_foundations.py`'s per-family data tables (`SPECS_AWAITING_GROUNDING`, `TRUSTED_API_POLICIES`, `COMPUTING_HAND_MODELS`, `ENVIRONMENT`, `INPUT_PRECONDITIONS`) into `admin/foundations.d/<family>.toml` (protecting `/proofs/allowed-axioms.d/` and `/admin/foundations.d/` in `.github/CODEOWNERS`, while keeping verification logic and `HUMAN_REVIEWED_FOUNDATIONS` cleanly separated in `admin/lean_foundations.py`).
3. Delete the monolithic `admin/check-hand-model-quotes` bash registry by moving Rust item-quote directives inline into each hand-model `.lean` file's header (scanned by a generic Python checker), updating `admin/ledger`'s `hand_models()` discovery to scan inline `-- quote:` headers (alongside any remaining upstream-repo quotes in `admin/prove`) and verifying every `COMPUTING_HAND_MODELS` entry with Rust source and every bespoke `*Binding.lean` declares quotes so coverage can never silently drop.

Non-goals: altering any proof mark (`✓` vs `assumed`), modifying `HUMAN_REVIEWED_FOUNDATIONS` or `AWAITING_HUMAN_REVIEW` policy, weakening `.github/CODEOWNERS` protection, or duplicating [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) or [foundation-single-source-and-ratchet](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md).

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` inner-loop & DAG audit): ✅ shard `benchmarks/verified.toml`, `proofs/allowed-axioms.jsonl`, `admin/lean-reviewed`, and `admin/lean_foundations.py` per-family data tables under `.github/CODEOWNERS`, and replace `admin/check-hand-model-quotes` with inline Lean-file quote directives (rejected: sharding only `verified.toml` + quotes; inline quotes only).

Evidence (reproducible directly from `git log --since='90 days ago' --first-parent -- <file>` and file structure at `HEAD`):
- `benchmarks/verified.toml`: 263 commits in 90 days (144 in 14 days), combining all 182 `[[verified]]` entries across every primitive family in one file.
- `admin/lean_foundations.py`: 62 commits in 10 days, mixing verification logic, signatures, and per-family spec/model/policy dictionaries in one file.
- `admin/check-hand-model-quotes`: one central bash script listing all 69 `check_quote` entries across all architectures and families.
- `admin/lean-reviewed` (46 commits in 14 days) and `proofs/allowed-axioms.jsonl` (33 commits in 14 days): single append-only files touched by disjoint proof PRs on every new reviewed module or allowed axiom.

Implementation guidance:
1. **Shard `benchmarks/verified.toml` -> `benchmarks/verified/<family>.toml`**:
   - Add a shared loader (in `admin/bench-report` / `admin/lean_dependencies.py` / `admin/ledger` / `admin/audit`) reading every `benchmarks/verified/*.toml` in deterministic sorted order, preserving `admin/bench-report`'s existing overlap/ambiguity semantics (note: valid entries repeat `(library, operations, arch, cpu)` across distinct `since` and `os` values—e.g. pre- and post-`since` `mlkem768-encaps` rows—so any cross-shard uniqueness check must key on the full `(library, operations, arch, os, cpu, since)` tuple rather than rejecting valid historical rows).
   - Update `.github/CODEOWNERS` (`/benchmarks/verified/`), `quest.toml`, `admin/lean-modules` (`CHECKS["verdicts"].paths`), `.github/workflows/prove.yml`, `admin/bench-report-test`, `admin/test-lean-dependencies`, and `CONTRIBUTING.md` (keeping `admin/lean_dependencies.py`'s `INPUT_PATHSPECS` and `admin/prove`'s `result_hash` hashing only the derived theorem roots and described names from `benchmarks/verified/`, matching today's monolith so editing a `since`, `note`, or `cpu` field does not falsely stale proof keys).
2. **Shard `allowed-axioms.jsonl`, `lean-reviewed`, and `lean_foundations.py` data tables**:
   - Split `proofs/allowed-axioms.jsonl` into `proofs/allowed-axioms.d/<scope>.jsonl` (`lean-std.jsonl`, `hol-x86_64.jsonl`, `hol-aarch64.jsonl`, `hol-armv7.jsonl`, `abi.jsonl`, `vg.jsonl`, etc.), updating `admin/kernel-replay.lean`, `admin/ledger`, and `admin/prove` to load the directory deterministically and reject duplicate entries across shards.
   - Move `admin/lean-reviewed` into `admin/foundations.d/reviewed/<family>.txt` and move the per-family data dictionaries from `admin/lean_foundations.py` (`SPECS_AWAITING_GROUNDING`, `TRUSTED_API_POLICIES`, `COMPUTING_HAND_MODELS`, `ENVIRONMENT`, `INPUT_PRECONDITIONS`) into `admin/foundations.d/<family>.toml` loaded by `admin/lean_foundations.py` (leaving `AUDITED_FOUNDATIONS`, `HUMAN_REVIEWED_FOUNDATIONS`, `AWAITING_HUMAN_REVIEW`, and checking logic in `admin/lean_foundations.py`).
   - **Required fingerprint & protection updates**: add `/proofs/allowed-axioms.d/` and `/admin/foundations.d/` to `.github/CODEOWNERS` **and** add both directories to `INPUT_PATHSPECS` in `admin/lean_dependencies.py`, `result_hash` in `admin/prove:7249`, `CHECKS["verdicts"].paths` in `admin/lean-modules`, `quest.toml`, and `.github/workflows/prove.yml`, so any edit inside a policy or allowlist shard invalidates proof keys and evidence digests identically to editing the old monoliths (while keeping `benchmarks/verified/` out of `INPUT_PATHSPECS` and `result_hash` and hashed only via its derived roots, matching today's monolith).
3. **Inline hand-model quote directives (`admin/check-hand-model-quotes`)**:
   - Define a structured header comment format inside each hand-model `.lean` file (e.g., `-- quote: rind/src/low/x86_64/p256_vg.rs | pub(crate) fn public_key( | ...`, supporting multi-file blocks for composite models like `EcdsaDispatch` or `AesGcmModel`) and migrate every `check_quote` entry from `admin/check-hand-model-quotes`.
   - Replace `admin/check-hand-model-quotes` with a generic Python scanner reusing `admin/check-quote.sh` / `admin/proof-quotes` extraction logic, update `admin/ledger`'s `hand_models()` (`admin/ledger:198-216`) to read inline `-- quote:` directives from `proofs/Rind/**/*.lean` (alongside remaining upstream-repo `check_quote` lines in `admin/prove` such as `curve25519-dalek`), and enforce in `admin/ledger` that every bespoke `*Binding.lean` and every Rust-backed `COMPUTING_HAND_MODELS` module (exempting pure intrinsic models without Rust source such as `Simd.lean`) declares verified `-- quote:` directives.
4. **Verify**:
   - Coordinate `@kixelated` approval per `CONTRIBUTING.md#signed-foundations` (PR edits `.github/CODEOWNERS`-owned files).
   - Add negative tests verifying (a) duplicate full-tuple `(library, operations, arch, os, cpu, since)` entries across `benchmarks/verified/*.toml` (while allowing distinct `since`/`os` historical rows) or duplicate entries across `proofs/allowed-axioms.d/*.jsonl` fail loudly, (b) editing a file under `admin/foundations.d/` or `proofs/allowed-axioms.d/` changes both `admin/lean_dependencies.py`'s input digest and `admin/prove key lean`, (c) a hand-model Lean file missing `-- quote:` fails `admin/ledger`, and (d) a mismatched Rust item quote fails immediately.
   - Confirm exact before/after parity of loaded `verified` entries, `allowed-axioms`, `lean_foundations` tables, and `admin/bench-report check`; run `admin/ledger-test`, `admin/test-lean-dependencies`, `admin/bench-report-test`, `admin/proof-quotes-test`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - exercises `admin/kernel-replay.lean` and Lean checks on Linux (`azure-x64` or `azure-arm`)

## Related

- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - shards `lean-proofs.json` and decouples derived markdown (independent; can land in either order)
- [Single-source AUDITED_FOUNDATIONS and ratchet AWAITING_HUMAN_REVIEW](/quest/m0/prose-diet/foundation-single-source-and-ratchet.md) - also edits `admin/lean_foundations.py` under `CODEOWNERS`
- [Split upstream Lean DAG hubs and enforce leaf-proof visibility hygiene](/quest/m0/proof-ergonomics/split-lean-upstream-hubs-and-visibility.md) - updates reviewed module names cleanly once sharded
