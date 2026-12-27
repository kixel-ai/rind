# [S] Shard benchmarks/verified.toml by family and inline hand-model quotes

## Goal

Eliminate the two remaining high-churn central proof-registry merge-conflict magnets left monolithic after [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) while keeping `CODEOWNERS` trust-boundary policy centralized and easy to audit:
1. Shard `benchmarks/verified.toml` (182 entries; 263 commits in 90 days) into per-family files under `benchmarks/verified/<family>.toml` (`aes.toml`, `chacha.toml`, `rsa.toml`, `nist.toml`, `curve25519.toml`, `mlkem.toml`, `mldsa.toml`, `slhdsa.toml`, `hash.toml`, `hpke.toml`, `external.toml`), updating `.github/CODEOWNERS` to `/benchmarks/verified/`.
2. Delete the monolithic `admin/check-hand-model-quotes` bash registry (69 entries) by moving Rust item-quote directives inline into each hand-model `.lean` file's header (scanned by a generic Python checker), updating `admin/ledger`'s `hand_models()` discovery to scan inline `-- quote:` headers (alongside any remaining upstream-repo quotes in `admin/prove`) and verifying every `COMPUTING_HAND_MODELS` entry with Rust source and every bespoke `*Binding.lean` declares quotes so coverage can never silently drop.

Non-goals: scattering `proofs/allowed-axioms.jsonl`, `admin/lean-reviewed`, or `admin/lean_foundations.py` across multiple `.d/` directory trees (trimmed in W8-P7 so `CODEOWNERS` trust-boundary policy stays centralized and easy to audit), altering any proof mark (`✓` vs `assumed`), modifying `HUMAN_REVIEWED_FOUNDATIONS` or `AWAITING_HUMAN_REVIEW` policy, weakening `.github/CODEOWNERS` protection, or duplicating [shard-lean-proofs-and-decouple-derived-docs](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md).

## Plan

Trimmed 2026-12-26 (W8-P7 adversarial audit, narrowing the 2026-12-25 inner-loop audit): ✅ shard `benchmarks/verified.toml` by family and replace `admin/check-hand-model-quotes` with inline `-- quote:` directives in Lean headers, while keeping `proofs/allowed-axioms.jsonl`, `admin/lean-reviewed`, and `admin/lean_foundations.py` as single auditable `CODEOWNERS` files (rejected: scattering trust-boundary policy across three new `allowed-axioms.d/`, `foundations.d/`, and `foundations.d/reviewed/` directory trees, which inflates `kernel-replay.lean`, `admin/prove`, `quest.toml`, and `CODEOWNERS` audit surface for low-churn files).

Evidence:
- `benchmarks/verified.toml`: 263 commits in 90 days (144 in 14 days), combining all 182 `[[verified]]` entries across every primitive family in one file.
- `admin/check-hand-model-quotes`: one central bash script listing all 69 `check_quote` entries across all architectures and families.

Implementation guidance:
1. **Shard `benchmarks/verified.toml` -> `benchmarks/verified/<family>.toml`**:
   - Add a shared loader (in `admin/bench-report` / `admin/lean_dependencies.py` / `admin/ledger` / `admin/audit`) reading every `benchmarks/verified/*.toml` in deterministic sorted order, preserving `admin/bench-report`'s existing overlap/ambiguity semantics (keying any cross-shard uniqueness check on the full `(library, operations, arch, os, cpu, since)` tuple so valid historical pre-`since` rows remain accepted).
   - Update `.github/CODEOWNERS` (`/benchmarks/verified/`), `quest.toml`, `admin/lean-modules` (`CHECKS["verdicts"].paths`), `.github/workflows/prove.yml`, `admin/bench-report-test`, `admin/test-lean-dependencies`, and `CONTRIBUTING.md` (keeping `admin/lean_dependencies.py`'s `INPUT_PATHSPECS` and `admin/prove`'s `result_hash` hashing only derived theorem roots and described names from `benchmarks/verified/`, matching today's monolith).
2. **Inline hand-model quote directives (`admin/check-hand-model-quotes`)**:
   - Define a structured header comment format inside each hand-model `.lean` file (e.g., `-- quote: rind/src/low/x86_64/p256_vg.rs | pub(crate) fn public_key( | ...`, supporting multi-file blocks for composite models like `EcdsaDispatch` or `AesGcmModel`) and migrate every `check_quote` entry from `admin/check-hand-model-quotes`.
   - Replace `admin/check-hand-model-quotes` with a generic Python scanner reusing `admin/check-quote.sh` / `admin/proof-quotes` extraction logic, update `admin/ledger`'s `hand_models()` (`admin/ledger:198-216`) to read inline `-- quote:` directives from `proofs/Rind/**/*.lean` (alongside remaining upstream-repo `check_quote` lines in `admin/prove`), and enforce in `admin/ledger` that every bespoke `*Binding.lean` and every Rust-backed `COMPUTING_HAND_MODELS` module (exempting pure intrinsic models without Rust source such as `Simd.lean`) declares verified `-- quote:` directives.
3. **Verify**:
   - Coordinate `@kixelated` approval per `CONTRIBUTING.md#signed-foundations` (PR edits `.github/CODEOWNERS`-owned files).
   - Add negative tests verifying (a) duplicate full-tuple `(library, operations, arch, os, cpu, since)` entries across `benchmarks/verified/*.toml` fail loudly while distinct `since`/`os` historical rows pass, (b) a hand-model Lean file missing `-- quote:` fails `admin/ledger`, and (c) a mismatched Rust item quote fails immediately.
   - Confirm exact before/after parity of loaded `verified` entries and `admin/bench-report check`; run `admin/ledger-test`, `admin/test-lean-dependencies`, `admin/bench-report-test`, `admin/proof-quotes-test`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - exercises `admin/kernel-replay.lean` and Lean checks on Linux (`azure-x64` or `azure-arm`)

## Related

- [Shard benchmarks/lean-proofs.json and decouple committed ledger and benchmark markdown](/quest/m0/proof-ergonomics/shard-lean-proofs-and-decouple-derived-docs.md) - shards `lean-proofs.json` and decouples derived markdown (independent; can land in either order)
- [Split upstream Lean DAG hubs](/quest/m0/proof-ergonomics/split-lean-upstream-hubs-and-visibility.md) - reduces rebuild blast radius across Lean modules
