# [S] Revert Nix PATH dev-command shims and keep minimal shell/gate fixes

## Goal

Revert [PR #3293](https://github.com/kixel-ai/rind/pull/3293)'s Nix `PATH`-wrapping `cargo-guard` and `lake-guard` shims in `flake.nix` (and supersede/close draft [PR #3298](https://github.com/kixel-ai/rind/pull/3298)), keeping only the genuinely useful pieces that do not break Nix shell hashes, user `PATH` toolchains, or secondary Lean workspaces:

1. **Delete `cargo-guard` and `lake-guard` from `flake.nix`** (restoring the pre-`#3293` `hol-light` and dev-shell derivations, removing the per-invocation Bash fork on every `cargo`/`lake` call, eliminating collateral sibling-binary `PATH` stripping at `flake.nix:653-664, 700-710`, removing `lake-guard` blocking `spec/` and `proofs/verified-garbage/`, and deleting the 11-line `PATH`-stripping workaround in `sh/test-mbx-toolchain.sh:13-23`).
2. **Keep the macOS Bash 3.2 fix in `sh/ci.sh`** (indexed arrays instead of `declare -A` / `[[ -v ... ]]`, along with its syntax/regression check in `sh/test-guards.sh` or `sh/test-dispatch.sh`).
3. **Keep clean `QUEST_GATE_LEASE` / `QUEST_GATE_ADMITTED` auto-gating in `sh/ci.sh` and `sh/dispatch.sh`**, fix `admin/prove` and `admin/bench-report` to recognize both `QUEST_GATE_LEASE` and `QUEST_GATE_ADMITTED` (from `quest 0.39.44`), and align `CONTRIBUTING.md:5` so documented commands (`just ci`, `just check`) do not instruct callers to double-wrap them in `quest gate`.

Non-goals: re-introducing prose rules for `cargo test` or `lake build` into `AGENTS.md` (harness hooks / `quest context` already handle agent command discipline outside `flake.nix`), or changing CI job selection in `quest.toml`.

## Plan

Decided 2027-01-01 (Maintainer, `/quest-plan` 35h PR audit): ✅ revert [PR #3293](https://github.com/kixel-ai/rind/pull/3293)'s Nix `PATH`-wrapping dev-command guards (and supersede/close draft [PR #3298](https://github.com/kixel-ai/rind/pull/3298)), retaining only `sh/ci.sh`'s macOS Bash 3.2 fix and clean `QUEST_GATE_LEASE`/`QUEST_GATE_ADMITTED` auto-gating in `sh/ci.sh` and `sh/dispatch.sh` (rejected: keeping `#3293` + `#3298` and layering more `flake.nix` shim fixes; keeping `#3293` + `#3298` as-is).

Implementation steps:

1. **Revert the `flake.nix` `PATH` shims and `sh/test-mbx-toolchain.sh` workaround:**
   - Remove `cargo-guard` and `lake-guard` from `flake.nix`, restoring clean `default`, `prove`, and `hol-light` dev shells (confirming `hol-light`'s derivation matches pre-`#3293` so existing HOL Light caches hit).
   - Remove the `PATH`-stripping workaround from `sh/test-mbx-toolchain.sh:13-23` and trim `sh/test-guards.sh` to cover only the retained Bash 3.2 + `QUEST_GATE_LEASE`/`QUEST_GATE_ADMITTED` gate checks.
2. **Fix `QUEST_GATE_LEASE` handling and `CONTRIBUTING.md:5`:**
   - Accept both `QUEST_GATE_LEASE` and `QUEST_GATE_ADMITTED` in `sh/ci.sh`, `sh/dispatch.sh`, `admin/prove`, `sh/prove.sh`, and `admin/bench-report` (carrying over `#3298`'s valid `QUEST_GATE_LEASE` fix and `admin/memory-budget-test` coverage).
   - Update `CONTRIBUTING.md:5` so callers are not told to wrap already-auto-gated `just ci` / `just check` in `quest gate`.
3. **Close draft [PR #3298](https://github.com/kixel-ai/rind/pull/3298) once this PR lands:**
   - Mark `Supersedes: #3298` in the PR body and comment on `#3298` once merged.
   - Update [trim-agents-md-and-fold-adapter-rules](/quest/m0/trim-agents-md-and-fold-adapter-rules.md) if still open so it does not cite the reverted `flake.nix` guards.
4. **Verify:**
   - Run `sh/test-guards.sh`, `sh/test-mbx-toolchain.sh`, `sh/test-dispatch.sh`, `admin/memory-budget-test`, and `just ci` (verifying `bash 3.2` compatibility on macOS or via `bash --compat32` / static guard).

## Hosts

- linux - runs `nix develop` shell checks and `just ci`

## Related

- [Trim AGENTS.md, fold adapter rules, and guard private-repo leaks](/quest/m0/trim-agents-md-and-fold-adapter-rules.md) - references dev-command guards in its Goal/Related
