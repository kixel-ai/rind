# [M] The pull request side of the merge queue runs from its own workflow

## Goal

A pull request's Queue jobs, the `Queue guard` job and the `queue-build.yml@main` call whose jobs skip there, run from `.github/workflows/queue-pr.yml`, the convention kixel-ai/quest and moq-dev/moq use, and `queue.yml` runs only for `merge_group`. No pull request run, a fork's included, adds a suite of the workflow a merge group is judged by, so none can hide that group's required contexts. kixel-ai/dotfiles' `bin/repo-settings` lists and allows the new file, so pull requests still get their contexts after GitHub blocks `pull_request_target` on 2026-12-02.

## Plan

Declined from [kixel-ai/rind#1222](https://github.com/kixel-ai/rind/pull/1222)'s review as a follow-up to that emergency fix; the maintainer asked to plan it on 2026-11-29. GitHub reads only the latest check suite of each workflow on a commit. A fork PR whose head is a live merge group's commit, which is public on its `gh-readonly-queue/` branch, starts a `queue.yml` run there whose guard fails and whose build call reports nothing; that later suite could hide the group's contexts and stall the group until it times out. #1222 noted this as untested. In its own workflow the PR run makes a suite of a different workflow, so the group's `queue.yml` suite stays the latest of its own.

Agent: m0, since a stalled group holds every merge, and the event policy's Dec 2 cutover makes the rename a change to the admission path that must not break it.

- Move the guard and the PR-side build call into `queue-pr.yml` on `pull_request_target`, same types (`opened, synchronize, reopened, edited`), and leave `queue.yml` on `merge_group` only with its build call. Keep the guard: both workflows report the same `Queue build / Build` and `Queue build / Build aarch64 Linux` contexts, so a skipped call on a group's commit could still pass the group unbuilt. Name `queue-pr.yml`'s workflow apart from `Queue`, as quest's `Queue (pull request)`, and move the comments that explain each side with it. Update CONTRIBUTING.md's queue paragraph.
- `pull_request_target` reads main's copy, so `queue-pr.yml` first runs on the first PR event after it lands. A PR whose last event predates that keeps its earlier contexts; one edited in between gets them from the new file.
- kixel-ai/dotfiles' `bin/repo-settings` (a dotfiles PR, merged around the rind PR): `PULL_REQUEST_WORKFLOWS` swaps `('kixel-ai/rind', 'queue.yml')` for `queue-pr.yml`. The `Pull request target` Actions event policy, which [kixel-ai/dotfiles#432](https://github.com/kixel-ai/dotfiles/pull/432) manages, derives its paths and allowed events from the listed files that run on `pull_request_target`. Today it includes rind's `queue.yml` and therefore allows `merge_group` too, since an event rule allows only the events it names. After the move it should include only `queue-pr.yml` and allow only `pull_request_target`, so `queue.yml`'s `merge_group` runs fall outside the policy. Check that the policy's comment, which cites rind's `merge_group` as its example, still holds, and that `repo-settings check` reports no drift for rind afterwards.
- Order around the cutover: the policy follows the files on `main`, so between the rind PR landing and `repo-settings` applying the policy, `queue-pr.yml` is unlisted. Before 2026-12-02 nothing blocks it; after, apply the policy right after the rind PR lands and edit any PR opened in the gap so it gets its contexts. Landing before 2026-12-02 avoids the gap.
- Verify on the real surface: after it lands, a same-repo PR and a fork PR each show both contexts skipped from `Queue (pull request)` and enter the queue, and a merge group passes on `queue.yml` alone. Reproduce the stall before the change if a fork PR on a group's commit can be made while a group builds; otherwise say the fix rests on GitHub's per-workflow suite rule.

## Related

- [The merge queue builds through mbx, warm across groups](/quest/m0/queue-warm-target.md) - also edits the queue's workflows
