#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
mkdir -p .tmp
scratch=$(mktemp -d .tmp/select-jobs-test.XXXXXX)
trap 'rm -rf -- "$scratch"' EXIT

fail() {
    printf 'select-jobs-test: %s\n' "$*" >&2
    exit 1
}

# Run the same shell step as GitHub Actions and inspect the job outputs.
select_jobs() {
    local step=$1 selection=$2
    : >"$scratch/output"
    JOBS=$selection GITHUB_OUTPUT="$scratch/output" bash -eo pipefail -c "$step" >/dev/null || return
    cat "$scratch/output"
}

reject() {
    local step=$1 selection=$2 message=$3
    if select_jobs "$step" "$selection" 2>"$scratch/error"; then
        fail "accepted '$selection'"
    fi
    if [[ -s "$scratch/output" ]] || ! grep -Fq -- "$message" "$scratch/error"; then
        cat "$scratch/error" >&2
        fail "unexpected rejection for '$selection'"
    fi
}

ctgrind=$(yq -r '.jobs.select.steps[] | select(.id == "select").run' .github/workflows/ctgrind.yml)
prove=$(yq -r '.jobs.select.steps[] | select(.id == "select").run' .github/workflows/prove.yml)

ctgrind_output=$(select_jobs "$ctgrind" 'build:ubuntu-latest,debug armv7:debug,no-neon')
[[ $(select_jobs "$ctgrind" 'armv7:no-neon,debug build:debug,ubuntu-latest') == "$ctgrind_output" ]] ||
    fail 'reordered ctgrind dispatch changed its outputs'
grep -Fxq 'jobs=["build","armv7"]' <<<"$ctgrind_output" || fail 'ctgrind job order changed'
grep -Fxq 'exclude={"build":[{"os":"ubuntu-24.04-arm"},{"build":"release"}],"armv7":[{"suite":"unit"},{"suite":"adapters"},{"build":"release"}]}' \
    <<<"$ctgrind_output" || fail 'ctgrind matrix exclusions changed'
key=$(sed -n 's/^key=//p' <<<"$ctgrind_output")
other_key=$(select_jobs "$ctgrind" 'build:ubuntu-latest,debug armv7:release,no-neon' | sed -n 's/^key=//p')
[[ $key =~ ^[a-f0-9]{64}$ && $other_key =~ ^[a-f0-9]{64}$ && $key != "$other_key" ]] ||
    fail 'ctgrind concurrency key does not distinguish different rows'

prove_output=$(select_jobs "$prove" 'cosim spec-tests:mlkem.a,digests')
[[ $(select_jobs "$prove" 'spec-tests:digests,mlkem.a cosim') == "$prove_output" ]] ||
    fail 'reordered prove dispatch changed its outputs'
grep -Fxq 'jobs=["cosim","spec-tests"]' <<<"$prove_output" || fail 'prove job order changed'
prove_exclusions=$(yq -o=json '.jobs.spec-tests.strategy.matrix.group' .github/workflows/prove.yml |
    jq -c '[.[] | select(. != "mlkem.a" and . != "digests") | {group: .}]')
grep -Fxq "exclude={\"spec-tests\":$prove_exclusions}" <<<"$prove_output" ||
    fail 'prove matrix exclusions changed'

for step in "$ctgrind" "$prove"; do
    reject "$step" 'missing' 'no job missing'
done
reject "$ctgrind" 'build  armv7' 'separate entries with single spaces'
reject "$ctgrind" 'armv7:debug armv7:release' 'name each job once'
reject "$ctgrind" 'armv7:debug,debug' 'values once'
reject "$ctgrind" 'armv7:debug,release' 'naming every value of an axis'
reject "$ctgrind" 'armv7:imaginary' 'has no row value imaginary'
reject "$ctgrind" 'armv7:wycheproof' 'has no row value wycheproof'
reject "$ctgrind" 'x86_64-portable:no-adx' 'takes no row filter'
reject "$prove" 'lean  cosim' 'separate entries with single spaces'
reject "$prove" 'lean cosim lean' 'name each job once'
reject "$prove" 'spec-tests:digests,digests' 'values once'
reject "$prove" 'spec-tests:imaginary' 'has no row value imaginary'

# The release preflight follows ctgrind's reusable workflow from its caller.
release_fixture="$scratch/release"
mkdir -p "$release_fixture/.github/workflows"
git -C "$release_fixture" init -q
cp .github/workflows/ctgrind{,-jobs}.yml "$release_fixture/.github/workflows/"
release_check="$PWD/sh/release-check.sh"
(cd "$release_fixture" && bash "$release_check" --check)
for event in schedule workflow_dispatch; do
    CONDITION="github.event_name == '$event'" yq '.jobs.build.if = strenv(CONDITION)' \
        .github/workflows/ctgrind-jobs.yml >"$release_fixture/.github/workflows/ctgrind-jobs.yml"
    if (cd "$release_fixture" && bash "$release_check" --check) 2>"$scratch/error"; then
        fail "release preflight accepted a $event-only ctgrind job"
    fi
    grep -Fq "ctgrind-jobs.yml compares the event: if: github.event_name == '$event'" "$scratch/error" ||
        fail "release preflight missed the $event condition in ctgrind-jobs.yml"
done
