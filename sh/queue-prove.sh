#!/usr/bin/env bash
# The merge queue's choice of Lean check for a candidate (queue-build.yml's
# `Prove changed` job), over its diff against BASE, the `main` it builds on.
#
# Usage: sh/queue-prove.sh select BASE
#        GH_REPO=owner/repo GH_TOKEN=... sh/queue-prove.sh evidence BASE
#
# `select` writes `check=` to GITHUB_OUTPUT:
#
# - `none`: the diff reaches no Lean module or check;
# - `scoped`: `just prove lean --changed BASE` checks what it reaches;
# - `replay`: `admin/lean-modules` refused to scope the diff (its exit 2), as
#   for another Lean toolchain or Mathlib, so `evidence` must pass instead.
#
# Any other failure of the selection fails here.
#
# `evidence` passes only if the PR whose commit last changed the toolchain or
# the Lake manifest pins exactly the candidate's, and a prove.yml run that a
# writer dispatched on that PR's head passed with its `lean` job. The PR's head
# is what review read and the queue picked, and only writers can dispatch, so
# neither another branch's run nor a workflow a fork adds counts. It covers the
# PR's own tree: what `main` gained since the PR last merged it waits for the
# nightly run. GH_TOKEN needs actions: read.
set -euo pipefail

usage="usage: sh/queue-prove.sh select|evidence BASE"
[[ $# -eq 2 && -n $2 ]] || {
    echo "$usage" >&2
    exit 2
}
mode=$1 base=$2
cd "$(git rev-parse --show-toplevel)"
pins=(proofs/lean-toolchain proofs/lake-manifest.json)

fail() {
    echo "::error::$1" >&2
    exit 1
}

select_check() {
    local selected status=0 check=scoped
    selected=$(python3 admin/lean-modules --changed "$base") || status=$?
    case $status in
        0) grep -qE '^(module|check) ' <<<"$selected" || check=none ;;
        2) check=replay ;;
        *) fail "admin/lean-modules could not select what this candidate reaches (exit $status, above)." ;;
    esac
    echo "queue-prove: $check ($(grep -c '^module ' <<<"$selected" || true) modules;" \
        "steps: $(sed -n 's/^check //p' <<<"$selected" | paste -sd' '))" >&2
    echo "check=$check" >>"${GITHUB_OUTPUT:-/dev/stdout}"
}

require_evidence() {
    local pin commit title number head runs run lean
    : "${GH_REPO:?sh/queue-prove.sh evidence needs GH_REPO, the repository as owner/repo}"
    : "${GH_TOKEN:?sh/queue-prove.sh evidence reads the runs of prove.yml with GH_TOKEN}"
    commit=$(git log -1 --format=%H "$base..HEAD" -- "${pins[@]}")
    [[ -n $commit ]] || fail "This candidate needs a full Lean replay but changes neither ${pins[0]} nor ${pins[1]}."
    # The queue squashes each pick to `<PR title> (#<number>)`.
    title=$(git log -1 --format=%s "$commit")
    [[ $title =~ \(#([1-9][0-9]*)\)$ ]] || fail "Cannot tell which PR changed the Lean pins: commit $commit, '$title', names none."
    number=${BASH_REMATCH[1]}
    # By Git, since reading a PR through the API takes another permission.
    git fetch --quiet --no-tags origin "refs/pull/$number/head"
    head=$(git rev-parse FETCH_HEAD)

    for pin in "${pins[@]}"; do
        [[ $(git rev-parse "$head:$pin") == "$(git rev-parse "HEAD:$pin")" ]] ||
            fail "PR #$number's head $head has another $pin than this candidate, so no replay of it counts here. Merge main into the PR, run its full replay again, and queue it once that passes."
    done
    runs=$(gh api "repos/$GH_REPO/actions/workflows/prove.yml/runs?head_sha=$head&event=workflow_dispatch&status=success&per_page=100" \
        --jq ".workflow_runs[] | select(.head_sha == \"$head\" and .event == \"workflow_dispatch\" and .conclusion == \"success\") | .id")
    for run in $runs; do
        # A dispatch that names other jobs passes with `lean` skipped.
        lean=$(gh api "repos/$GH_REPO/actions/runs/$run/jobs?per_page=100" --jq '[.jobs[] | select(.name == "lean") | .conclusion] | first // "missing"')
        if [[ $lean == success ]]; then
            echo "queue-prove: https://github.com/$GH_REPO/actions/runs/$run passed a full Lean replay of PR #$number at $head, with this candidate's Lean pins" >&2
            return
        fi
    done
    fail "This candidate changes the Lean toolchain or a package under every proof, which needs a full replay no queue build has time for, and prove.yml has no passing one with its lean job on PR #$number's head $head. Run 'gh workflow run prove.yml --repo $GH_REPO --ref <the PR's branch> -f all=true', and queue the same head again once it passes."
}

case $mode in
    select) select_check ;;
    evidence) require_evidence ;;
    *)
        echo "$usage" >&2
        exit 2
        ;;
esac
