# [S] Fast-path non-Rust PRs past mbx setup and preflight proofs before quest gate

## Goal

Skip `jdx/mr-boxington-action`, private-state cleanup, and `mbx setup` in `.github/workflows/queue-build.yml` when `sh/ci.sh --query` selects no Rust/Cargo or `shell` tasks (and exit immediately without starting `mbx` or `nix develop` when zero tasks are selected, as on `Build aarch64 Linux` for non-Rust diffs), and run fast (<2s) offline proof checks that a Lean run cannot repair (`admin/lean-modules`, `admin/check-hand-model-quotes`, `admin/proof-quotes check`) in `sh/prove.sh` before entering `quest gate` and `nix develop .#prove`, so non-Rust PRs stop dropping on unrelated `mbx` failures and broken proof PRs fail in 2 seconds instead of queuing behind host Lean slots.

Non-goals: host-side content-addressed Nix dev-shell snapshots (`kixel-ai/dotfiles#861`), running `admin/ledger check` before `just prove lean` (since `just prove lean --changed` is what repairs edited-foundation digests and stale ledger state), changing runner trust boundaries or rulesets, or weakening any queue check or proof gate.

## Plan

Evidence from git history, CI runs, and local agent transcripts (2026-12-25 audit):
- Pure quest-planning PR [kixel-ai/rind#2828](https://github.com/kixel-ai/rind/pull/2828) was dropped twice from the merge queue (runs `51770361980` and `51769842841`) inside `jdx/mr-boxington-action` before any selected task ran; `queue-build.yml` currently runs `mr-boxington-action`, private-state cleanup, and `mbx setup --yes` unconditionally on every candidate even when zero Rust tasks are selected.
- Locally, `admin/prove` already runs `admin/proof-quotes check` and `admin/lean-modules` before translations or `hold_lean_host` (`admin/prove:335-341`), but `sh/prove.sh:10` enters `quest gate --timeout 12h sh/subshell.sh prove -- admin/prove "$@"` first, so agents wait in the host CPU/Lean-slot queue (44 `quest gate` friction waits in 350 Codex sessions) and start the `prove` dev shell before those fast offline checks run.

Implementation guidance:
1. **`.github/workflows/queue-build.yml` (`Build` and `Build aarch64 Linux`)**:
   - After `Resolve diff base`, query affected tasks with `CHECK_QUEUE=1 sh/ci.sh "$BASE" --query` directly on the self-hosted runner's host PATH (`quest`, `jq`, `git`, `bash` are already present on `public` and `public-linux-arm64`; fall back cleanly if a host lacks `jq`).
   - Emit step outputs `has_tasks` (true if at least one task is selected) and `needs_mbx` (true if any of `rs`, `abi-check`, `drop-listings`, `scope`, `wasm-fixture`, `kani`, `esp32s3-poly1305`, or `shell` is selected—including `shell` so `sh/test-mbx-toolchain.sh` never silently skips when `sh/` or `flake.nix` changes).
   - Gate `jdx/mr-boxington-action`, `Drop another mbx version's private state`, and `Cargo shim` on `steps.select.outputs.needs_mbx == 'true'`.
   - Gate `nix develop --command quest gate just ci "$BASE"` on `steps.select.outputs.has_tasks == 'true'` so empty selections (such as `Build aarch64 Linux` on non-Rust diffs) succeed immediately without starting `mbx` or `nix develop`.
2. **`sh/prove.sh`**:
   - Before calling `quest gate`, when the subcommand is `lean` (including `--changed`) or empty, run only fast (<2s) offline proof checks that a Lean build cannot repair and that need only host `python3`/`git`: `python3 admin/lean-modules` (module headers/visibility), `admin/check-hand-model-quotes`, and `admin/proof-quotes check` (skipping when `RIND_PROVE_NO_PREFLIGHT=1` is set; deliberately excluding `admin/ledger check`, which fails on edited/new foundations until `just prove lean --changed` refreshes `benchmarks/lean-proofs*`).
   - Fail immediately with the exact script output before acquiring `quest gate` or entering `sh/subshell.sh prove` when any preflight check fails.
3. **Verify**:
   - Test `CHECK_QUEUE=1 sh/ci.sh <base> --query` on a pure `quest/` diff, a `sh/` diff, and a `rind/src/` diff; run `actionlint`, `zizmor --offline .github`, `sh/test-dispatch.sh`, `sh/test_affected.py`, and `just ci`.
   - Confirm `sh/prove.sh` fails in <2s without entering `quest gate` on a planted hand-model quote mismatch or missing `module` header, and still allows `just prove lean --changed` to run when a foundation edit makes `admin/ledger check` fail.

## Related

- [Speed up post-ci-diet CI, caching, and merge-queue tail latency](/quest/m0/ci-speed/README.md) - parent CI speedup group
