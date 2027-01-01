# [S] Fix prove-bytes merge-queue HOL Light rebuilds and scope PR triggers

## Goal

Eliminate the live 22.5-minute merge-queue `prove-bytes` CPU regression on `public-linux-arm64` (8 consecutive 22–23m queue runs on 2027-01-01 after PR `#3242` + PR `#3293`, burning ~1.5 CPU-h per Rust merge) and stop pure-Rust `rind/src/mid/`, `rind/src/high/`, and `rind/src/low/portable/` edits from triggering full `prove-bytes` (4 release builds + 5 upstream repo checks + standalone `RindIsa` Lake build/audit + HOL Light statement printers) without weakening the merge-queue trust boundary:

1. **Decouple `hol-axioms` cache keys from `devShells.hol-light.drvPath`:** In `admin/prove_lib/hol_axioms.py:72`, replace `shell("hol-light")` with a narrow tool-identity key covering only the packages that compile/assemble/run HOL Light statement printers (`hol-light-pkg`, OCaml/findlib/camlp5, and `debian-cross-tools`), so unrelated `flake.nix` changes (like `cargo-guard` or `shellHook` edits) stop invalidating `main`'s `actions/cache` `hol-axioms-*.tar.gz` archives.
2. **Preserve the merge-queue cache trust boundary:** Keep `.github/workflows/queue-build.yml` restoring `hol-axioms-*.tar.gz` strictly from `main`'s `actions/cache` (never reading the shared-token `artifacts.kixel.quest` store inside the merge gate, preserving `sh/tasks/prove-bytes.sh`'s trust boundary), and keep printing on a genuine cache miss (such as a `thirdparty/s2n-bignum/` or `admin/prove_lib/hol_axioms.py` PR) so legitimate HOL Light / s2n-bignum PRs remain landable within the 60-minute queue budget. Local runs continue sharing `hol-axioms-*.tar.gz` through `admin/prove_lib/cache.py`.
3. **Scope `[tests.prove-bytes]` `paths` in `quest.toml`:** Narrow `[tests.prove-bytes]` `paths` from broad `rind/src/` to the files that can actually change imported assembly bytes, Apple bytes, `RindIsa` assembly listings, or HOL Light axioms (`rind/src/low/x86_64/`, `rind/src/low/aarch64/`, `rind/src/low/mod.rs`, `rind/src/low/macros.rs`, `rind/build.rs`, `rind/Cargo.toml`, `Cargo.toml`, `Cargo.lock`, `flake.nix`, `flake.lock`, `ALGORITHMS.md`, `thirdparty/s2n-bignum/`, `proofs/hol-light/`, `proofs/Rind/*/Generated/`, `proofs/Rind/{Aarch64,X86_64}/Release/`, `proofs/verified-garbage/RindIsa/`, `admin/parse-asm/`, `admin/import-*`, `admin/prove*`, `admin/apple-bytes*`, `admin/hol-axioms*`, `admin/test-hol-axioms`, `admin/assembly-wrapper-bindings`, `admin/wrapper-abi/`), while keeping full `rind/src/` drop-glue coverage in `[tests.drop-listings]`, `admin/lean-modules` `CHECKS["isa"]`, nightly `drop-listings-full`, and nightly `prove / bytes`.

Non-goals: weakening nightly `prove / bytes` or release-gate byte verification (`sh/release-proved.sh`), letting the merge queue trust forgeable `artifacts.kixel.quest` HOL Light statements, reverting the 2026-12-30 maintainer decision to keep `prove-bytes` in `tier = "pr"`, or duplicating [harden-prove-bytes-win64-stack-and-apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) (PR `#3280`) or [revert-nix-dev-command-guards](/quest/m0/revert-nix-dev-command-guards.md).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit): ✅ keep scoped `prove-bytes` in `tier = "pr"` and keep the merge queue strictly on `main`'s `actions/cache` (printing on genuine misses), while fixing `admin/prove_lib/hol_axioms.py:72`'s `devShells.hol-light` key coupling and narrowing `paths` off pure-Rust `mid/`/`high/`/`portable/` edits (rejected: reading forgeable `artifacts.kixel.quest` archives in the merge queue; failing fast on genuine `s2n-bignum`/`hol_axioms.py` misses; reverting `#3242`).

Verified evidence (2027-01-01):
- Runs `53077560252`, `53080104809`, `53087656666`, `53128279493`, `53159177749`, `53163263016`, `53166386228`, and `53170383293`: `Queue build / Build` (x86_64) finished in ~1m16s while `Queue build / Build aarch64 Linux` blocked 22m–23m on every Rust PR (including `#3281`, a 2-line edit to `rind/src/mid/sha3.rs`) because `#3293` changed `devShells.hol-light.drvPath`, missing every `hol-axioms-*.tar.gz` key at `admin/prove_lib/hol_axioms.py:72`.
- Even on a warm cache, `quest.toml:825` triggers `[tests.prove-bytes]` (`cache = false`) on every `rind/src/` file, invoking `isa.rind_isa()` (`lake.build` + `olean_audit` + both-arch `drop-glue`), 4 release builds (Linux + Apple x86_64/aarch64), and 5 upstream repo checks (`admin/prove_lib/bytes.py:86-125`).

Implementation steps:
1. **Narrow the `hol-axioms` cache key (`admin/prove_lib/hol_axioms.py`, `admin/prove_lib/keys.py`):**
   - Replace `shell("hol-light")` at `admin/prove_lib/hol_axioms.py:72` with a deterministic fingerprint of only the HOL Light printer tool store paths (`hol-light-pkg`, `ocaml`/`ocamlopt`/`camlp5`/`findlib`, and the `x86_64`/`aarch64` `debian-cross-tools` assemblers) so unrelated `flake.nix` changes (Rust bumps, `elan`, `shellHook` edits) preserve `main`'s `actions/cache` HOL Light statement archives.
   - Keep `.github/workflows/queue-build.yml` and `sh/tasks/prove-bytes.sh` restoring strictly from `main`'s `actions/cache` (never setting `ARTIFACT_CACHE_URL` in the queue) and printing on genuine misses (e.g., `s2n-bignum` or printer edits).
2. **Narrow `[tests.prove-bytes]` `paths` (`quest.toml`, `sh/test_affected.py`):**
   - Narrow `[tests.prove-bytes]` `paths` in `quest.toml:824-846` from `rind/src/` to `rind/src/low/x86_64/`, `rind/src/low/aarch64/`, `rind/src/low/mod.rs`, `rind/src/low/macros.rs`, plus existing assembly/HOL/proof paths, and update `sh/test_affected.py` to match (keeping full `rind/src/` coverage in nightly `prove / bytes`).
   - Verify mechanically in `sh/test_affected.py` against `admin/prove-bytes list` and `proofs/verified-garbage/RindIsa/` that every checked assembly routine lives under the narrowed `paths` (and if any routine lives outside `low/{x86_64,aarch64}/`, include its exact path).
3. **Verify:**
   - Coordinate cleanly with open PR `#3280` (`admin/prove_lib/bytes.py`, `admin/prove-bytes*`) and [revert-nix-dev-command-guards](/quest/m0/revert-nix-dev-command-guards.md).
   - Add regression tests in `admin/prove-lib-test` proving unrelated `flake.nix` `shellHook` edits do not change `hol-axioms` keys while HOL Light / OCaml / assembler path changes do, verify `sh/test_affected.py`, and pass `just ci`.

## Hosts

- linux - tests `devShells.hol-light`, `admin/prove-lib-test`, and `sh/test_affected.py`
- aarch64 - verifies merge-queue `prove-bytes` behavior on `azure-arm`

## Related

- [Harden prove-bytes, win64-stack, and apple-bytes](/quest/m0/harden-prove-bytes-win64-stack-and-apple-bytes.md) - coordinate edits to `admin/prove_lib/bytes.py` (PR `#3280`)
- [Revert Nix PATH dev-command shims and keep minimal shell/gate fixes](/quest/m0/revert-nix-dev-command-guards.md) - reverts `#3293`'s `flake.nix` edit that triggered today's miss
- [Split vartime by backend and trim just ci](/quest/m0/ci-speed/split-vartime-and-cache-pr-tasks.md) - companion PR/queue CPU reduction
