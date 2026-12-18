# [S] Rehearse queue-landed release PR recognition across release-plz and proof checks

## Goal

Verify that a Kixel Quest queue-landed release PR is recognized as merged by GitHub and triggers the proof selector, release proof gate, and `release-plz` on the exact same landed commit before cutting 0.6.0.

## Plan

`.release-plz.toml` sets `release_always = false`, `sh/release-proved.sh` queries `GET /repos/{owner}/{repo}/commits/{sha}/pulls`, and `.github/workflows/prove.yml`'s `select` job (landed in [kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198)) uses the same commit-to-PR association to run strict `lean` on release pushes. Previously, commits landed by Kixel Quest's queue left their PRs closed rather than merged on GitHub, making `commits/{sha}/pulls` return `[]` so all three checks silently skipped queue-landed release commits.

Decided 2026-12-17 (maintainer, `/quest-import`): ✅ fix same-repo merge-queue PR closure in `kixel-ai/quest` ([kixel-ai/quest#2179](https://github.com/kixel-ai/quest/issues/2179)) and verify the whole release path with a no-publish rehearsal before landing open 0.6.0 release PR [kixel-ai/rind#1830](https://github.com/kixel-ai/rind/pull/1830) (rejected: switching only the shell predicates to a version-bump diff or commit trailer, which leaves stock `release-plz` broken and risks spoofed publish triggers).

After [kixel-ai/quest#2179](https://github.com/kixel-ai/quest/issues/2179) ships:

- Run a no-publish rehearsal on a queue-landed commit confirming all three checks agree on the exact same landed SHA:
  1. Assert in the rehearsal itself that `GET /repos/kixel-ai/rind/commits/{sha}/pulls` returns the expected merged `release-plz-*` PR for the landed release commit (failing the rehearsal on a missing or mismatched association, since `sh/release-proved.sh` skips unrecognized commits by design).
  2. `prove.yml`'s `select` job schedules strict `lean` on a release push and skips it on an ordinary queued commit.
  3. `sh/release-proved.sh` skips ordinary commits (where `commits/{sha}/pulls` is empty or has no `release-plz-*` PR) and requires a passing `prove` run on the release commit's inputs for recognized releases (failing when no passing `prove` run exists).
  4. `release-plz` (`release_always = false`) recognizes the merged release PR in a no-publish check, and ignores ordinary queued commits and mismatched associations.
- Confirm open 0.6.0 release PR [kixel-ai/rind#1830](https://github.com/kixel-ai/rind/pull/1830) is unblocked once the rehearsal passes.

[release-gate](/quest/m0/release-checks/release-gate.md) will eventually delete `sh/release-proved.sh` and `prove.yml`'s `push` trigger once its `stable`-branch prerequisites land.

## Waiting

- kixel-ai/quest: https://github.com/kixel-ai/quest/issues/2179 - mark same-repo queue-landed PRs MERGED on GitHub so GET /repos/{owner}/{repo}/commits/{sha}/pulls associates the landed commit with its PR

## Closes

- [#2201](https://github.com/kixel-ai/rind/issues/2201)

## Related

- [release-gate](/quest/m0/release-checks/release-gate.md) - will eventually delete these PR lookups once its stable-branch prerequisites land
