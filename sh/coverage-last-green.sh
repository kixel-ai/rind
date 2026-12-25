#!/usr/bin/env bash
# Find the last scheduled run whose coverage gate passed on a commit HEAD
# holds, for `admin/coverage-gate blame`: print its commit, and download its
# tier files into DIR. DIR stays empty when any of them has expired, or when
# the run uploaded none, as those before the gate existed.
#
# The gate is nightly.yml's `coverage / gate` job, whatever the rest of that run
# did. coverage.yml ran on its own schedule before nightly.yml called it.
#
# Usage: sh/coverage-last-green.sh DIR
# Needs GH_TOKEN with `actions: read`, GITHUB_REPOSITORY, and full history.
set -euo pipefail

dir=${1:?usage: sh/coverage-last-green.sh DIR}
repo=repos/${GITHUB_REPOSITORY:?GITHUB_REPOSITORY is required}
mkdir -p "$dir"

# Newest first, and only from main's own schedule, so the artifacts are trusted.
runs() {
    gh api --paginate "$repo/actions/workflows/$1/runs?branch=main&event=schedule&per_page=100${2:-}" \
        --jq '.workflow_runs[] | "\(.id) \(.head_sha)"'
}

passed() {
    local gates
    gates=$(gh api --paginate "$repo/actions/runs/$1/jobs?filter=all&per_page=100" \
        --jq '.jobs[] | select(.name == "coverage / gate" and .conclusion == "success") | .id') || exit
    [[ -n $gates ]]
}

take() {
    local run=$1 sha=$2 artifacts
    # Every measure job's artifact has a dash after its system's name, unlike
    # `coverage.baseline` and `coverage-blame`.
    artifacts=$(gh api --paginate "$repo/actions/runs/$run/artifacts?per_page=100" \
        --jq '.artifacts[] | select(.name | test("^coverage-.+-")) | .expired')
    if [[ -z $artifacts || $artifacts == *true* ]]; then
        echo "run $run passed at $sha, but its tier files are gone" >&2
    else
        gh run download "$run" --repo "$GITHUB_REPOSITORY" --pattern 'coverage-*-*' --dir "$dir"
        echo "run $run passed at $sha" >&2
    fi
    echo "$sha"
}

nightly=$(runs nightly.yml)
while read -r run sha; do
    [[ -n $run ]] || continue
    if git merge-base --is-ancestor "$sha" HEAD && passed "$run"; then
        take "$run" "$sha"
        exit
    fi
done <<<"$nightly"
older=$(runs coverage.yml '&status=success')
while read -r run sha; do
    [[ -n $run ]] || continue
    if git merge-base --is-ancestor "$sha" HEAD; then
        take "$run" "$sha"
        exit
    fi
done <<<"$older"
echo "error: no scheduled coverage run ever passed" >&2
exit 1
