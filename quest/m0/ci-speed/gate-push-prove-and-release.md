# [S] Gate non-release prove.yml and release.yml pushes as stopgaps and narrow bytes cache key

## Goal

Stop non-release pushes to `main` from running `prove.yml` (`bytes`, `keys`, `hol-light-*`, `cosim`) and `release.yml` (`Plz`), moving `release-plz release-pr` refreshes to a daily schedule without full Nix devShell overhead, and narrow `bytes`'s `result_inputs` cache key in `admin/prove` so unrelated Rust/doc edits no longer invalidate `bytes` on every run.

Non-goals: replacing `release-gate.md`'s full `stable` promotion/publishing architecture (the push gates in `prove.yml` and `release.yml` are temporary stopgaps deleted when [release-gate](/quest/m0/release-gate.md) lands, while the narrowed `bytes` key persists); skipping proofs on actual `release-plz-*` PR merges (`sh/release-proved.sh` continues to require passing `prove.yml` including `lean`).

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ land both stopgaps (`prove.yml` non-release push gating + `release.yml` `Plz` gating / daily `release-pr` refresh) now plus narrow `bytes`'s cache key for immediate ~200h/30d and -98% `public-async` queue-wait relief while [release-gate](/quest/m0/release-gate.md) waits on `dotfiles` `stable` rulesets (rejected: `prove.yml` stopgap only; waiting on `release-gate.md` for both).

Observed 30-day empirical baseline (`2026-11-25..2026-12-25 UTC`):
- `prove.yml` ran `1,274` times/30d (`~35` pushes/day even after PR #2623), burning `~160–240` self-hosted exec-h/30d and causing `2,716.8h` of `public-async` queue wait in 8.5d (`~9,500h/30d`, p95 wait `5.8h`). `bytes` misses almost every push because `admin/prove:1079-1089` hashes all of `rind/src/`, `Cargo.toml`, `Cargo.lock`, `ALGORITHMS.md`, and `benchmarks/verified.toml`.
- `release.yml` ran `554` times/30d (`8.39h/8.5d` ≈ `~37–39` hosted h/30d), yet only **3** `chore: release` PRs merged in 30d (`0` in the last 8.5d); `99.5%` of runs download the full Nix `default` devShell (`56s`) and run `release-plz release-pr` (`162s`) for nothing.

Implementation guidance:
1. **Gate non-release pushes in `.github/workflows/prove.yml`**:
   - Apply the same `(inputs.mode || github.event_name != 'push' || needs.select.outputs.release == 'true')` guard that `lean` already uses at `.github/workflows/prove.yml:565` (from PR #2198) to `bytes` (`:226`), `keys` (`:320`), `hol-light-aarch64` (`:403`), `hol-light-x86_64` (`:425`), `hol-light-armv7` (`:447`), and `cosim` (`:476`).
   - `nightly.yml` (`mode: push`), `weekly.yml` (`mode: full`), `workflow_dispatch`, and pushes landing a `release-plz-*` PR continue to run all proof checks normally.
2. **Narrow `bytes`'s cache key (`admin/prove:1079-1089`)**:
   - Audit every file `admin/prove bytes` actually reads and remove over-broad inputs (`ALGORITHMS.md`, `benchmarks/verified.toml`, non-assembly/non-wrapper `rind/src/` files where safe, or split the cheap metadata/manifest lints from the 4-target `cargo rustc` + `llvm-objdump` byte comparison) so unrelated Rust/doc edits hit `bytes`'s cached verdict. Keep `admin/prove` fail-closed on any missing input hash.
3. **Gate `release.yml` `Plz` on release commits & move `release-plz release-pr` to daily**:
   - Have `.github/workflows/release.yml`'s `proofs` job (`sh/release-proved.sh:36-42`, which already inspects `commits/$commit/pulls` for `^release-plz-`) emit `has_release=true|false` as a job output.
   - Gate `release` (`Plz`, `.github/workflows/release.yml:69`) on `needs.proofs.outputs.has_release == 'true' || github.event_name == 'workflow_dispatch'`, so non-release pushes skip `Plz` entirely (`254s -> 16s`).
   - Run `release-plz release-pr` once daily on a schedule (using prebuilt `release-plz` installed via pinned `taiki-e/install-action` instead of downloading the full Nix `default` devShell, keeping `persist-credentials: false`, minimal permissions, and pinned SHAs per `ci.md`), while actual crate publishing (`release-plz release` + `sh/cargo-publish.sh` + attestations) remains in `release.yml` on `release-plz-*` merge and dispatch.
4. **Verify**: Run `actionlint`, `zizmor --offline .github`, `sh/alert.sh check`, `sh/test_nightly.py`, `sh/test_affected.py`, `sh/release-check.sh --check`, and `just ci`.

## Related

- [Gate stable with release-checks.yml and publish from it daily](/quest/m0/release-gate.md) - supersedes the `prove.yml` push and `release.yml` stopgaps on cutover
- [Confirm the bytes timeout on public-async-arm64 after the printer speedup](/quest/m0/proof-speed/bytes-printer-wall-time.md) - tracks `bytes` wall time on `public-async-arm64`
