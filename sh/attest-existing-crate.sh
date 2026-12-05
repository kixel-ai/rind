#!/usr/bin/env bash
# Describe a registry archive checked by this invocation, independently of
# its publisher. The workflow gives this assertion its own predicate type.
set -euo pipefail

usage='usage: sh/attest-existing-crate.sh CRATE@VERSION SUBJECTS_DIRECTORY PREDICATE'
selection=${1:?$usage}
subjects=${2:?$usage}
predicate=${3:?$usage}
name=${selection%%@*}
if ! cargo metadata --locked --no-deps --format-version 1 |
    jq -e --arg name "$name" '
        .packages | any(.name == $name and (.publish == null or .publish == ["crates-io"]))' >/dev/null; then
    echo "error: $name is not a publishable workspace crate" >&2
    exit 1
fi
digest=$("$(dirname "$0")/crate-subject.sh" "$selection" "$subjects")
repo="${GITHUB_SERVER_URL:?}/${GITHUB_REPOSITORY:?}"
jq -n --arg crate "$selection" --arg sha256 "$digest" \
    --arg run "$repo/actions/runs/${GITHUB_RUN_ID:?}/attempts/${GITHUB_RUN_ATTEMPT:?}" \
    '{crate: $crate, registry: "https://crates.io", digest: {$sha256}, verificationRun: $run}' >"$predicate"
