# [L] Decompose the 7,437-line admin/prove Bash monolith into modular Python

## Goal

Extract declarative Charon/Aeneas extraction specs (`proofs/extract/<arch>.toml`) and inline Lean snippets out of `admin/prove`, decompose the 7,437-line Bash+heredoc monolith into modular Python under `admin/prove_lib/` (keeping `admin/prove` as a thin CLI entrypoint), and replace `declare -f` hashing in `result_inputs` with per-module Python file hashes, so proof and Rust PRs stop colliding on one script and `admin/prove` becomes unit-testable.

Non-goals: relocating `sh/` and `admin/` into `tools/`, weakening `sh/prove.sh`'s nested `quest gate` refusal ([kixel-ai/rind#2534](https://github.com/kixel-ai/rind/pull/2534)), altering proof soundness or replay checks, or duplicating the copy-isolation work in `/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md`.

## Plan

Decided 2026-12-25 (maintainer, `/quest-plan` proof/CI velocity audit): ✅ split `admin/prove` now in place in `m0`, accepting one proof-cache invalidation while proof velocity is hottest, reversing the 2026-12-11 deferral in the since-pruned `unify-tools-and-thirdparty.md` ([kixel-ai/rind#2828](https://github.com/kixel-ai/rind/pull/2828)) (rejected: deferring into `m4`).

Evidence (post-`quest-task-cache`): `admin/prove` is the #2 highest-churn file in the repo (204 commits in the last 600; 61.2% of `rind/src/` commits and 56.8% of new-`.lean` commits touch it), caused 21 transcript merge conflicts (13 Codex, 8 Claude), and is the #1 failing repo command in 350 Codex sessions (330 failures). It embeds 17 inline `python3 -` heredocs, 179 `sed` calls, literal Lean code (`admin/prove:6012`), 953-line `translates`, 715-line `aes_modes_32`, and 697-line `armv7_funs_external_items`.

Implementation guidance:
1. **Declarative extraction specs (`proofs/extract/<arch>.toml`)**:
   - Move all Charon/Aeneas `--start-from` / `--include` / `--opaque` flag arrays and target `RUSTFLAGS` (currently in `translates`, `extract_armv7`, `extract_kdf`, `extract_der`, `extract_reuse_cache`, `extract_argon2`) into per-architecture TOML files under `proofs/extract/` (`x86_64.toml`, `aarch64.toml`, `armv7.toml`, `portable.toml`, `mcu.toml`, `shared.toml`).
   - Move any embedded Lean source definitions (e.g., `vg_hmac_none` at `admin/prove:6012`) into real tracked `.lean` files under `proofs/Rind/`.
2. **Modular Python package (`admin/prove_lib/`) + thin `admin/prove` entrypoint**:
   - Split orchestration cleanly into focused modules (`cli.py`, `keys.py`, `extract.py`, `lean.py`, `hol_light.py`, `bytes.py`, `cosim.py`, `vg.py`, `dalek.py`, `drop_listings.py`, `cache.py`) with zero inline heredocs and uniform subcommand/flag parsing.
   - Replace Bash `declare -f` hashing in `result_inputs` (`admin/prove:1043-1107`) with hashing the specific `admin/prove_lib/<module>.py` files each job (`hol-light-*`, `cosim`, `bytes`, `lean`) imports—so editing `hol_light.py` never invalidates `lean` or `bytes` keys and vice versa.
3. **Preserve exact cache-key & CLI contracts**:
   - Keep the existing `admin/prove` CLI interface (`bytes`, `hol-light`, `cosim`, `vg`, `dalek`, `lean [--changed | --replay | <module>...]`, `external-kernels`, `quotes`, `spec-tests`, `drop-listings`, `session`, `key <check>`), `sh/prove.sh`'s immediate exit 2 under `QUEST_GATE_ADMITTED` ([kixel-ai/rind#2534](https://github.com/kixel-ai/rind/pull/2534)), and the Windows Git Bash wrapper (`admin/windows-shell`) working unchanged.
   - Note: this one-time refactor changes `result_hash` keys on `main`; schedule landing away from a release window and verify `admin/prove key lean`, `key bytes`, `key hol-light x86_64`, and `just prove lean --changed` on Linux.
4. **Verify**:
   - Add unit tests for `proofs/extract/*.toml` loading and per-job key isolation (editing `hol_light.py` leaves `key lean` unchanged).
   - Run `just ci`, `admin/prove-test` (via `quest.toml`), `just prove lean --changed`, and `sh/subshell.sh hol-light -- admin/prove key bytes`.

## Hosts

- linux - exercises `admin/prove` Lean, bytes, and key subcommands on `azure-x64` or `azure-arm`

## Related

- [Scope --changed Lean verdicts to affected families and parallelize Charon](/quest/m0/proof-ergonomics/incremental-changed-verdicts-and-charon-cache.md) - touches `admin/prove` extraction/verdict flow; prefer landing before (or coordinating closely with) this Bash-to-Python rewrite to avoid rebasing conflicts
- [Isolate generated Lean files in proofs/.generated/ and replace sed copy hacks with copies.toml](/quest/m0/proof-ergonomics/isolate-generated-lean-and-copies-manifest.md) - extracts the copy-generation half into `admin/lean-copies` (prefer landing before this rewrite)
- [Auto-verify quest.toml task inputs and derive admin/prove result_hash lists](/quest/m0/ci-speed/trace-task-inputs-and-result-hash.md) - verifies per-module `result_hash` input completeness automatically (easiest after this rewrite)
