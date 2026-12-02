# [M] Promote main to stable and run release-checks.yml and stock release-plz on stable

## Goal

`kixel-ai/rind` validates and adopts the uniform `main` + `stable` release workflow (rind's side of `kixel-ai/quest`'s `spike-stable-release-plz.md`), with `.github/workflows/release-checks.yml` gating every release on the exact commit that ships:

- A `stable` branch (cut from the latest released commit, protected by `dotfiles`'s `stable` ruleset and merge queue) runs `release-checks.yml` (`release-gate`) and `quest check --release` (holding any promotion or backport while `main`'s `quest/m0/` holds a quest) on every candidate. Promotions (`quest-sync/main-to-stable -> stable`, refreshed by [one-nightly](/quest/m0/nightly-green/one-nightly.md)) carry zero version bumps and always require manual maintainer merge.
- Stock upstream `release-plz` runs on `stable` (with warm `mbx` and pinned `CARGO_TARGET_DIR`, never on `main` pushes) and maintains its Release PR on `stable`. A deterministic bump-only detector lets bump-only `release-plz` PRs (touching only manifest version/internal-dep version lines, lockfiles, and `CHANGELOG.md`) take a fast path (`gate` + `cargo package` dry-run + `quest check --release`) instead of re-running the full cross-arch matrix that already passed on `stable`.
- Manual cherry-pick backports target `stable` directly (also gated by `release-checks.yml`, `quest check --release`, and `cargo-semver-checks` denying accidental API breaks). A minor-version release on `stable` still requires the benchmark refresh CONTRIBUTING.md specifies before landing.
- When `stable` advances, a post-land workflow checks exact tip-tree equality (`stable^{tree} == main^{tree}`) and runs the decisive trial merge (`git merge-tree --write-tree main stable` against `main^{tree}`, with no `git diff --quiet` precheck): if it conflicts or differs, it opens or updates a low-risk `quest-sync/stable-to-main -> main` merge-commit PR (otherwise closing any stale back-sync PR).
- Direct cuts (`release.yml` dispatches, `pyrind-cryptography` cuts from commits without a passing `release-checks` verdict, `dart-release.yml` tag paths, and hand-published first versions) run `release-checks.yml` on the exact commit they publish (authorized on `stable`'s queue or `main`'s/stable's history, never arbitrary refs), enforced by the `publish` and `pub.dev` deployment protection rule.

`sh/release-check.sh`, `just release-check`, `sh/release-proved.sh`, `release.yml`'s Proofs job, and `prove.yml`'s `push` trigger are deleted.

Non-goal: making the release checks fast (owned by [speed](/quest/m0/release-checks/speed.md)), or rolling `stable` out to other repositories (owned by `kixel-ai/quest`).

## Plan

Why: rind 0.4.0's release ([kixel-ai/rind#1058](https://github.com/kixel-ai/rind/pull/1058), 2026-11-27 to 29) needed the maintainer and an agent for about two days because `just release-check` ran locally and went stale whenever `main` moved.

Decided 2026-11-29 (maintainer, `/quest-plan`), still standing:

- ✅ Releases gate on CI alone (rejected: keeping mutation testing; running the check by hand).
- ✅ The maintainer controls release timing manually (now via approving/merging `main -> stable` promotions and `release-plz` PRs on `stable`, which then land and publish by themselves once checks pass; rejected: auto-promoting or auto-merging every green `main`).
- ✅ A release that raises rind's minor version does not land on approval alone while the benchmark refresh CONTRIBUTING.md's Releases section requires is missing.
- ✅ A pass means every job the release checks run passed, with no list of tolerated failures.

Decided 2026-12-01 and 2026-12-02 (maintainer, [kixel-ai/quest#1158](https://github.com/kixel-ai/quest/pull/1158) and `/quest-run` settling [kixel-ai/rind#1384](https://github.com/kixel-ai/rind/issues/1384)), superseding closed [kixel-ai/quest#1154](https://github.com/kixel-ai/quest/pull/1154)'s single-branch `quest-release/` release-pick model:

- ✅ Re-plan `release-gate` and [one-nightly](/quest/m0/nightly-green/one-nightly.md) as rind's part of `kixel-ai/quest`'s `spike-stable-release-plz.md`, which runs `main -> stable` promotion, stock `release-plz` on `stable` with a bump-only fast path, backports, and automated `quest-sync/stable-to-main -> main` back-sync on rind first (rejected: keeping release picks in `main`'s queue, which required the `quest-release/` ref #1158 dropped).
- ✅ Every release candidate runs `release-checks.yml` on `stable`'s merge queue (reusing warm task-cache hits from `main`'s green nightly where deterministic), and weekly suites plus interop stay signal-only.

The plan:

- Build `.github/workflows/release-checks.yml` (`on: workflow_call` with `ref`, plus `workflow_dispatch`) calling the reusable suites from [one-nightly](/quest/m0/nightly-green/one-nightly.md) with [speed](/quest/m0/release-checks/speed.md)'s scope (`build` less signal-only legs, `Check`, `quality lints`, `regenerate`, `sanitizers`, `python`, `openssl-libraries`, and `prove` via Quest's task cache; excluding interop `openmls`, `dart-libraries`, and weekly/signal-only suites). Keep self-hosted runner group admission pinned to `@main` (or `@stable` once admitted by `dotfiles`'s runner group rules) and bind authorized refs to `stable`'s queue or `main`/`stable` history so `stable`-only backports are allowed while arbitrary unmerged refs never run privileged checks.
- Configure `stable` (in coordination with `dotfiles`'s `stable` branch ruleset) so `stable`'s merge queue runs `release-checks.yml` + `quest check --release` on every candidate, and runs the deterministic bump-only fast path (`gate` + `cargo package` dry-run + `quest check --release`) when a `release-plz` PR touches only manifest version/internal-dep version lines, `Cargo.lock`, and `CHANGELOG.md` (any code, feature, build-script, or workflow edit forces full `release-checks.yml`).
- Move `release-plz` PR creation and publishing to `stable` (warm `mbx` and pinned `CARGO_TARGET_DIR`, never running on `main` pushes). Ensure every publish path (`release.yml`, `pyrind-cryptography`, `dart-release.yml`) builds and attests the exact commit whose `release-checks` passed, guarded by the `publish` and `pub.dev` deployment protection rule (and preserving the minor-release benchmark refresh check).
- Add the post-land `stable -> main` back-sync workflow: check exact tip-tree equality (`stable^{tree} == main^{tree}`) and run `git merge-tree --write-tree main stable` against `main^{tree}` (with no `git diff --quiet` precheck so submodule updates are never skipped). Open or update a low-risk merge-commit PR from `quest-sync/stable-to-main -> main` when it conflicts or differs, or close any stale open back-sync PR otherwise.
- Delete `sh/release-check.sh`, `just release-check`, `sh/release-proved.sh`, `release.yml`'s Proofs job, `prove.yml`'s `push` trigger, and `sh/dispatch.sh`'s `release-check.sh --check` step together. Update `CONTRIBUTING.md` and `TESTING.md` to document `main -> stable` promotion, `stable` backports, and `stable -> main` back-sync.
- Exercise all four spike paths on real commits and record timings and cache hit rates for `kixel-ai/quest`'s `spike-stable-release-plz.md`: (1) green nightly -> `main -> stable` promotion, (2) stock `release-plz` bump PR via fast path, (3) manual cherry-pick backport onto `stable` (held while `main`'s `quest/m0/` is non-empty, passing when clean, proving a green `main` nightly cannot mask a failing check on a `stable`-only backport), and (4) automated `quest-sync/stable-to-main -> main` back-sync.

## Waiting

- kixel-ai/quest: `quest/m0/ci/spike-warm-nightly.md` and `quest/m0/ci/m0-gate.md` land (`gh api repos/kixel-ai/quest/contents/quest/m0/ci/spike-warm-nightly.md` and `m0-gate.md` return 404), providing the warm hosted nightly, remote task cache, and `quest check --release` step that `stable`'s queue runs.
- kixel-ai/dotfiles: `stable` branch ruleset and runner-group admission cover `kixel-ai/rind`'s `stable` branch and `release-checks.yml`.

## Required

- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - makes the suites reusable workflows and wires the `main -> stable` Promotion PR refresh

## Related

- [speed](/quest/m0/release-checks/speed.md) - what the release checks run, and where
- [retire-alert-workflow](/quest/m3/retire-alert-workflow.md) - alerting once `alert.yml` is retired
