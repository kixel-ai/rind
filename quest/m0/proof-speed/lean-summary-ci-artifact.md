# [S] Upload lean-proofs.json from prove.yml and fetch it for benchmark report refreshes

## Goal

`.github/workflows/prove.yml`'s `lean` job always uploads the freshly verified `lean-proofs.json` summary as a GitHub Actions artifact on passing `main` runs, and `admin/bench-report refresh-lean` downloads and validates that artifact from the latest passing `main` `prove` run (mirroring `admin/bench-report weekly`) so benchmark report refreshes (`admin/bench-report render --from` / `--strict-lean`) never require a 2–4 hour local `admin/prove lean` run.

Non-goals: trusting branch/fork artifacts or weakening `admin/bench-report render --from` / `--strict-lean` verification (the downloaded summary must still pass schema, checksum, root-set, and `input_digest` validation against the target checkout), or making `admin/bench-report render` talk to the network.

## Plan

Decided 2026-12-18 (maintainer, `/quest-plan`): ✅ upload `lean-proofs.json` from `prove.yml`'s `lean` job on `main` and add an explicit `admin/bench-report refresh-lean` subcommand to fetch it (rejected: keeping local 2–4 hour `admin/prove lean` mandatory before every benchmark report refresh; auto-fetching inside `admin/bench-report render`, which would break offline rendering).

- In `admin/lean_dependencies.py` (building on [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)):
  - Always write the verified summary JSON (with current `inputs`, `theorems`, and `checksum`) to `.tmp/prove/kernel-replay/lean-proofs.json` when replay succeeds — even when it already matches `benchmarks/lean-proofs.json` byte-for-byte — so the CI upload step always finds the file.
- In `.github/workflows/prove.yml` (`lean` job):
  - After the `prove` action succeeds on `github.ref == 'refs/heads/main'` when `.tmp/prove/kernel-replay/lean-proofs.json` was produced (uncached Sunday/dispatch/miss runs), upload `.tmp/prove/kernel-replay/lean-proofs.json` as an Actions artifact named `lean-proofs` (using the pinned `actions/upload-artifact` SHA already in `prove.yml`).
- In `admin/bench-report`:
  - Add `admin/bench-report refresh-lean` (mirroring `admin/bench-report weekly`'s `gh` lookup of completed `main` workflow runs) to find the newest passing `prove.yml` run on `main` carrying a `lean-proofs` artifact, download it to a temporary directory, validate it through `read_summary(roots, check_inputs=True)` (or report clearly if `main` has moved past the latest Sunday/release Lean run), and write it to `benchmarks/lean-proofs.json`.
  - Add unit tests in `admin/bench-report-test` covering valid artifact adoption, tampered checksum rejection, mismatched root set rejection, and missing-artifact error reporting.
- Update `CONTRIBUTING.md`'s Benchmark proof marks instructions to document `admin/bench-report refresh-lean` and make copying `.tmp/prove/kernel-replay/lean-proofs.json` conditional on the driver emitting an updated file (addressing the minor doc nit noted on [kixel-ai/rind#2224](https://github.com/kixel-ai/rind/pull/2224)).
- Verify `admin/bench-report-test`, `sh/pins.sh`, `actionlint`, and `just ci` pass.

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speed epic
- [Move scheduled prove.yml runs to Sunday-only](/quest/m0/proof-speed/weekly-prove-schedule.md) - companion weekly Lean artifact producer
