# [S] Enforce dev-command best practices with mechanical guards instead of AGENTS.md prose

## Goal

Replace prose instructions that cross-host transcripts show agents routinely ignore (48%+ ungated `just check`/`just ci`, 65 plain `cargo test` runs, and 56 bare `lake build` runs across 5 days on `azure-arm`/`azure-x64`) with fail-fast mechanical guards so `AGENTS.md` carries zero operational command prose:

- **Auto-gate `just check`, `just fix`, and `just ci`:** Match `sh/prove.sh`'s pattern in `sh/ci.sh` (non-`--query`) and `sh/dispatch.sh` (`check` and `fix` actions, never `task` which runs inside `quest test`): when `GITHUB_ACTIONS != true`, `QUEST_GATE_ADMITTED` is unset, `RIND_NO_GATE != 1`, and `quest` is on `PATH`, re-exec through `quest gate` automatically so agents cannot bypass host admission/cgroup caps.
- **Fix `sh/ci.sh` on macOS host Bash 3.2:** Replace Bash 4-only `declare -A skip=()` in `sh/ci.sh:48` with a Bash 3.2-safe skip list (do **not** add an `IN_RIND_DEV_SHELL` guard to `sh/ci.sh`, because `.github/workflows/queue-build.yml:95` runs `CHECK_QUEUE=1 sh/ci.sh "$BASE" --query` on the host before entering the dev shell) so `just ci` and `just ci-select` work cleanly on host Bash 3.2 as well as inside `nix develop`.
- **Dev-shell `cargo` guard (`flake.nix`):** Prepend a thin `cargo` wrapper ahead of `mbx-shim` in Rust dev shells that delegates transparently to the next `cargo` on `PATH` (preserving `mbx`'s compile cache and `dev-cargo-path`) except when invoked as `cargo test` without `--doc`, `--no-run`, or `--list` (and with `RIND_ALLOW_CARGO_TEST != 1` and `GITHUB_ACTIONS != true`), where it exits `2` with an actionable one-line error pointing to `just test <family>` or `cargo nextest run --cargo-profile test-fast`.
- **Dev-shell `lake` guard (`flake.nix` + `admin/prove`):** Prepend a thin `lake` wrapper in `devShells.prove` that delegates to the next `lake` on `PATH` except when invoked as `lake build` without `--no-build` while `RIND_IN_PROVE != 1`, `RIND_ALLOW_LAKE_BUILD != 1`, and `GITHUB_ACTIONS != true`, where it exits `2` pointing to `just prove lean <Module>` (which uses `slean`). Export `RIND_IN_PROVE=1` from `admin/prove` / `admin/prove_lib/` so internal proof driver calls pass cleanly.
- **Negative and positive tests:** Prove mechanically in shell tests (under `[tests.shell]`) that each guard rejects the bad invocation with exit `2` and allows valid ones (`--doc`, `--no-run`, `--list`, `--no-build`, `RIND_IN_PROVE=1`, `RIND_ALLOW_*=1`, `QUEST_GATE_ADMITTED=1`, `--query`, `GITHUB_ACTIONS=true`, and `mbx` pass-through).

Non-goals: duplicating [PR #3255](https://github.com/kixel-ai/rind/pull/3255)'s host-capability fast-fail (`exit 2` on non-`x86_64` Kraken checks), duplicating [PR #3267](https://github.com/kixel-ai/rind/pull/3267)'s merge-queue scoped Lean gate, modifying `AGENTS.md` (owned by [trim-agents-md-and-fold-adapter-rules](/quest/m0/trim-agents-md-and-fold-adapter-rules.md)), or changing `sh/prove.sh`'s existing `quest gate` behavior.

## Plan

Decided 2026-12-31 (maintainer, `/quest-plan` context audit): ✅ convert recurring operational violations into mechanical guards (auto-gating `sh/ci.sh`/`sh/dispatch.sh`, dev-shell `cargo test` and bare `lake build` wrappers, and macOS Bash 3.2 safety in `sh/ci.sh`) rather than adding operational command prose to `AGENTS.md` (rejected: adding operational prose bullets to `AGENTS.md` without mechanical enforcement).

Implementation steps:

1. **Auto-gate `sh/ci.sh` and `sh/dispatch.sh` and fix `sh/ci.sh` Bash 3.2 compatibility:**
   - In `sh/ci.sh`: replace the Bash 4-only `declare -A skip=()` with a Bash 3.2-safe skip list (keeping host-shell execution working for `.github/workflows/queue-build.yml:95`'s `CHECK_QUEUE=1 sh/ci.sh "$BASE" --query` and host `just ci-select`), and for non-`--query` runs when `GITHUB_ACTIONS != true`, `CHECK_QUEUE` is unset, `QUEST_GATE_ADMITTED` is unset, `RIND_NO_GATE != 1`, and `command -v quest >/dev/null 2>&1`, `exec quest gate -- "$0" "$@"`.
   - In `sh/dispatch.sh`: for `check` and `fix` actions (never `task`), apply the same auto-gate check before dispatching modules, preserving `QUEST_GATE_ADMITTED` so nested or already-gated invocations never double-gate.
   - Verify `sh/test-dispatch.sh` and `sh/test-subshell.sh` still pass (setting `RIND_NO_GATE=1` inside fixture tests that stub commands).
2. **Add `cargo` and `lake` dev-shell guard wrappers in `flake.nix`:**
   - Build two tiny `pkgs.writeShellScriptBin` (or `runCommand`) guard packages—`cargo-guard` for Rust dev shells and `lake-guard` for `devShells.prove`—and append a small PATH-prepend snippet **after** `mbx-shim` in `mkDevShell` / `devShells.prove` so the guard sits at the front of `PATH` and strips only its own `bin/` directory from `PATH` before `exec cargo "$@"` / `exec lake "$@"` (preserving `mbx` shim resolution and `dev-cargo-path`).
   - `cargo-guard`: parse leading global flags (e.g. `+<toolchain>`, `--locked`, `--offline`, `-q`, `-v`, `--color=...`, `--config ...`, `-Z ...`) to detect the `test` subcommand; pass through immediately if `--doc`, `--no-run`, `--list`, `--help`, `-h`, `RIND_ALLOW_CARGO_TEST=1`, or `GITHUB_ACTIONS=true` is present; otherwise print the one-line nextest guidance to stderr and exit `2`. Audit internal scripts (`sh/`, `admin/`) to confirm every intentional `cargo test` call either passes `--doc`/`--no-run` or sets `RIND_ALLOW_CARGO_TEST=1` (e.g. `admin/x86-cpu` if it invokes `cargo test`).
   - `lake-guard`: in `devShells.prove`, detect `build` (after leading `-d <dir>`, `-f <file>`, `-q`, `-v`, etc.); pass through immediately if `--no-build`, `--help`, `-h`, `RIND_IN_PROVE=1`, `RIND_ALLOW_LAKE_BUILD=1`, or `GITHUB_ACTIONS=true` is present; otherwise print the one-line `just prove lean <Module>` guidance to stderr and exit `2`. Export `RIND_IN_PROVE=1` in `admin/prove` / `admin/prove_lib/` wherever the proof driver legitimately invokes `lake`.
3. **Add tests and verify:**
   - Add negative and positive unit tests in `sh/` (wired into `[tests.shell]` in `quest.toml`) exercising: (a) `cargo-guard` rejecting plain `cargo test -p rind`, allowing `cargo test --doc`, `cargo test --no-run`, `cargo test --list`, `cargo nextest`, `RIND_ALLOW_CARGO_TEST=1`, and delegating to a mock `mbx` `cargo` shim; (b) `lake-guard` rejecting bare `lake build Rind.Foo`, allowing `lake build --no-build`, `RIND_IN_PROVE=1`, and `RIND_ALLOW_LAKE_BUILD=1`; and (c) `sh/ci.sh` / `sh/dispatch.sh` auto-gating via a mock `quest` binary and skipping gating on `--query`, `task`, and `QUEST_GATE_ADMITTED=1`, plus running `sh/ci.sh --query` cleanly under Bash 3.2 semantics.
   - Update `sh/test-mbx-toolchain.sh:13` so it resolves `cargo` behind `cargo-guard` (confirming `cargo-guard` delegates to `$shim` rather than comparing `$(command -v cargo) != "$shim"`, which would silently print `skipped` and exit `0` whenever `cargo-guard` is first on `PATH`). Verify on a Linux host with `mbx` installed that `sh/test-mbx-toolchain.sh` actually executes its two-crate builds instead of skipping.
   - Verify with `nix develop --command just ci origin/main` (including `shell`, `nix`, `hygiene`, `quest`).

## Hosts

- linux - exercises `nix`, `shell`, `mbx` shim interaction, and `devShells.prove`

## Related

- [Trim AGENTS.md, fold adapter rules, and guard private-repo leaks](/quest/m0/trim-agents-md-and-fold-adapter-rules.md) - removes operational command prose from `AGENTS.md` once these guards enforce it mechanically
- [Classify and bound local prove failure burn and VG/HOL concurrency](/quest/m0/proof-speed/classify-and-bound-local-prove-failures.md) - companion mechanical guard failing fast on non-`x86_64` Kraken checks ([PR #3255](https://github.com/kixel-ai/rind/pull/3255))
- [Gate merge queue on scoped Lean proofs (just prove lean --changed)](/quest/m0/proof-speed/queue-scoped-lean-gate.md) - companion mechanical guard rejecting stale proofs and clobbered `benchmarks/lean-proofs/` shards in the merge queue ([PR #3267](https://github.com/kixel-ai/rind/pull/3267))
