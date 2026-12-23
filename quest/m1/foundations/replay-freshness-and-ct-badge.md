# [XS] Decide whether a bot refreshes lean-proofs.json

## Goal

After each full `prove.yml` run that passes on `main`, open or update a bot PR refreshing `benchmarks/lean-proofs.json`, which waits for the maintainer's CODEOWNERS approval. If the maintainer picks no bot, delete this quest instead.

Non-goals: merging the bot's PR automatically, or changing how the site decides freshness.

## Plan

Decided 2026-12-22 (maintainer, `/quest-plan` `✓` audit): ✅ open bot refresh PRs from passing `main` runs. [kixel-ai/rind#2567](https://github.com/kixel-ai/rind/pull/2567) landed the rest of that plan and left this out: it gives a second workflow write access to the repository, a wider trust boundary, which only the maintainer decides.

- Put it in its own workflow, so the proof jobs stay read-only. One job on `main`, started by a scheduled `prove.yml` run that passed, holds the access.
- The repository doesn't let `GITHUB_TOKEN` open pull requests, so the job needs a GitHub App token. Only `release.yml` has one today, from the `publish` environment. Give the bot an app of its own, limited to contents and pull requests, rather than the key that opens releases.
- The job copies the `lean-proofs` artifact onto a branch and opens the PR. It runs no repository code.
- A run passes only when no verdict differs, so such a PR changes only the recorded input digest. A night that finds a different verdict fails and uploads the right file.

## Waiting

- Maintainer: should a bot with write access open these PRs?
  - No bot (Recommended) - its PRs would carry no new verdict, and `admin/bench-report refresh-lean` already fetches the file when a strict render needs it.
  - Add the bot - `lean-proofs.json` stays current without anyone running a command, for a new app and a job that can push branches and open PRs.
