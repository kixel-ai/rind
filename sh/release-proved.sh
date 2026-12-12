#!/usr/bin/env bash
# The release's gate on rind's proofs, which gate no merge: for each release
# PR's commit that `main` gained since BEFORE, as sh/release.sh walks them,
# waits for a `strict` or `full` run of the prove workflow on main whose
# inputs are the release commit's, and fails unless one passed. Such a run
# checked the bytes, every HOL Light proof main had not passed on the same
# inputs, the Lean proofs through the kernel replay unless main passed them
# so on the same inputs, and the cosimulation: what the release's proofs rest
# on. A push's run, in `push` mode, skips the replay (`admin/prove --fast`),
# so it never counts; with no such run, this dispatches a `strict` one on
# main, whose head must have the release's inputs. The nightly's model and
# spec tests (`vg`, `neon`, `spec-tests`) are left to `just release-check`.
# release.yml runs this before publishing.
#
# Usage: GH_TOKEN=... GH_REPO=owner/repo sh/release-proved.sh [BEFORE]
# Without BEFORE, only HEAD is considered, as in sh/release.sh. GH_TOKEN needs
# actions: write, to dispatch, and pull-requests: read.
set -euo pipefail

before=${1:-}
: "${GH_TOKEN:?sh/release-proved.sh reads the runs of prove.yml with GH_TOKEN}"
: "${GH_REPO:?sh/release-proved.sh needs GH_REPO, the repository as owner/repo}"
cd "$(git rev-parse --show-toplevel)"

range=(--max-count=1 HEAD)
[[ -z "$before" ]] || range=("$before..HEAD")

# Polls a minute apart until a run passes. When every run there is has ended
# without passing, as when none ran or a nightly failed, it dispatches one
# strict run, waits up to 10 minutes for it to appear, and fails once it
# ends without passing. No run on main is cancelled by another (prove.yml).
# prove.yml names a dispatched or scheduled run for its mode; a push's run
# keeps its commit's title, so only the event tells it apart.
appear=10
strict='map(select((.event == "schedule" or .event == "workflow_dispatch") and (.display_title == "prove strict" or .display_title == "prove full")))'

for commit in $(git rev-list --first-parent --reverse "${range[@]}"); do
    # release-plz's own test for a release (release_always = false): a pull
    # request the commit belongs to came from a `release-plz-` branch. For a
    # commit on main, GitHub lists only the merged one that landed it.
    branches=$(gh api "repos/$GH_REPO/commits/$commit/pulls" --jq '.[].head.ref')
    grep -q '^release-plz-' <<<"$branches" || continue

    # Each glob as a pathspec, from the workflow as of the commit.
    mapfile -t paths < <(git show "$commit:.github/workflows/prove.yml" | yq -r '.on.push.paths[] | ":(glob)" + .')
    ((${#paths[@]})) || {
        echo "error: prove.yml at $commit lists no push paths" >&2
        exit 1
    }
    # The commits whose prove inputs are the release's: the last up to it to
    # change them, and each after it on main that changes none. A push
    # starts prove only at its head, which may be any of them.
    proved=$(git log --first-parent -1 --format=%H "$commit" -- "${paths[@]}")
    [[ -n "$proved" ]] || {
        echo "error: no commit up to $commit changed prove's paths" >&2
        exit 1
    }
    same=("$proved")
    for next in $(git rev-list --first-parent --reverse "$proved..HEAD"); do
        git diff --quiet "$next^" "$next" -- "${paths[@]}" || break
        same+=("$next")
    done
    echo "release-proved: release $commit has the prove inputs of ${same[*]}" >&2

    polls=0 dispatched='' ended=0
    while :; do
        # main's own strict runs: a nightly's, or one dispatched on main.
        runs=$(for sha in "${same[@]}"; do
            gh api "repos/$GH_REPO/actions/workflows/prove.yml/runs?head_sha=$sha&branch=main&per_page=100" \
                --jq '.workflow_runs[]'
        done | jq -s "$strict")
        if jq -e 'any(.[]; .conclusion == "success")' <<<"$runs" >/dev/null; then
            echo "release-proved: $(jq -r 'map(select(.conclusion == "success"))[0].html_url' <<<"$runs") passed" >&2
            break
        fi
        if jq -e 'all(.[]; .status == "completed")' <<<"$runs" >/dev/null; then
            if [[ -z $dispatched ]]; then
                head=$(gh api "repos/$GH_REPO/commits/main" --jq .sha)
                if [[ " ${same[*]} " != *" $head "* ]]; then
                    echo "error: no strict prove run passed on main at ${same[*]}, and main's head, $head, has other inputs, so a dispatch would not check the release's" >&2
                    jq -r '.[] | "  \(.conclusion) \(.html_url)"' <<<"$runs" >&2
                    exit 1
                fi
                gh workflow run prove.yml --repo "$GH_REPO" --ref main -f mode=strict
                echo "release-proved: dispatched a strict prove run on main at $head" >&2
                dispatched=1 ended=$(jq length <<<"$runs") polls=0
            elif (($(jq length <<<"$runs") > ended)); then
                echo "error: prove did not pass on main at ${same[*]}, which release $commit's proofs come from:" >&2
                jq -r '.[] | "  \(.conclusion) \(.html_url)"' <<<"$runs" >&2
                echo "After a flake, rerun its failed jobs, then this Release run; a real failure needs a fix and a new release PR." >&2
                exit 1
            elif ((polls >= appear)); then
                echo "error: the strict prove run dispatched on main at $head did not appear after $appear minutes" >&2
                exit 1
            fi
        fi
        polls=$((polls + 1))
        sleep 60
    done
done
