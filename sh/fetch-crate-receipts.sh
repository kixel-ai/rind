#!/usr/bin/env bash
# Emit receipts only for artifact IDs named by the protected publish job.
set -euo pipefail

repo=${GITHUB_REPOSITORY:?}
current_run=${GITHUB_RUN_ID:?}
current_attempt=${GITHUB_RUN_ATTEMPT:?}
current_event=${GITHUB_EVENT_NAME:?}
recover=${RECOVER:-}
repo_api="repos/$repo/actions"
publish_job=Plz
receipt_step='Record crate publication artifact'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

valid_id() { [[ "$1" =~ ^[1-9][0-9]*$ ]]; }

report_unavailable() {
    if grep -Eq '\(HTTP (404|410)\)$' "$tmp/api-error"; then
        echo "warning: $1 is no longer available" >&2
        return 0
    fi
    cat "$tmp/api-error" >&2
    return 1
}

# The dispatch range bounds receipts recovered from any other run.
range=(--max-count=1 HEAD)
if [[ -n "${BEFORE:-}" ]]; then
    before=$(git rev-parse --verify --end-of-options "$BEFORE^{commit}")
    range=("$before..HEAD")
fi
git rev-list --first-parent "${range[@]}" >"$tmp/commits"

fetch_artifact() {
    local run=$1 attempt=$2 event=$3 artifact=$4 name metadata expected actual
    valid_id "$artifact" || { echo 'error: invalid crate publication artifact ID' >&2; return 1; }
    valid_id "$attempt" || { echo 'error: invalid crate publication attempt' >&2; return 1; }
    name="crate-publications-$attempt"
    if ! metadata=$(gh api "$repo_api/artifacts/$artifact" 2>"$tmp/api-error"); then
        report_unavailable "crate publication artifact $artifact" || return 1
        return 0
    fi
    jq -e --arg artifact "$artifact" --arg run "$run" --arg name "$name" '
        (.id | tostring) == $artifact and (.workflow_run.id | tostring) == $run and .name == $name
    ' <<<"$metadata" >/dev/null
    if jq -e '.expired == true' <<<"$metadata" >/dev/null; then
        echo "warning: crate publication artifact $artifact expired" >&2
        return
    fi
    expected=$(jq -er '.digest | select(test("\\Asha256:[0-9a-f]{64}\\z"))' <<<"$metadata")
    gh api "$repo_api/artifacts/$artifact/zip" >"$tmp/receipts.zip"
    actual=$(sha256sum <"$tmp/receipts.zip")
    if [[ "$expected" != "sha256:${actual%% *}" ||
          "$(unzip -Z1 "$tmp/receipts.zip")" != "$name.jsonl" ]]; then
        echo "error: invalid crate publication artifact $artifact" >&2
        return 1
    fi
    unzip -p "$tmp/receipts.zip" "$name.jsonl" |
        jq -c --arg run "$run" --arg attempt "$attempt" --arg event "$event" \
            --rawfile commits "$tmp/commits" '
                ($commits | split("\n") | map(select(length > 0))) as $eligible
                | select(.commit | IN($eligible[])) | . + {$run, $attempt, $event}
            '
}

recover_attempt() {
    local run=$1 attempt=$2 event=$3 step member log marker
    # Match the server-reported job and successful step in this exact attempt.
    step=$(gh api --paginate "$repo_api/runs/$run/attempts/$attempt/jobs" |
        jq -sr --arg run "$run" --arg attempt "$attempt" --arg job "$publish_job" --arg step "$receipt_step" '
            map(.jobs[] | select(.name == $job and (.run_id | tostring) == $run and
                (.run_attempt | tostring) == $attempt))
            | if length > 1 then error("ambiguous crate publication job") else .[] end
            | select(.status == "completed")
            | .steps[] | select(.name == $step and .conclusion == "success") | .number
        ')
    [[ -n "$step" ]] || return 0
    if ! valid_id "$step"; then
        echo "warning: ambiguous crate publication step in run $run attempt $attempt" >&2
        return 0
    fi
    # Read only the server-separated step log. Never search the whole Plz log,
    # where Cargo and other programs can print text resembling the marker.
    member="$publish_job/${step}_$receipt_step.txt"
    if ! gh api "$repo_api/runs/$run/attempts/$attempt/logs" >"$tmp/logs.zip" 2>"$tmp/api-error"; then
        report_unavailable "crate publication step log in run $run attempt $attempt" || return 1
        return 0
    fi
    if [[ "$(unzip -Z1 "$tmp/logs.zip" | grep -Fxc -- "$member")" != 1 ]]; then
        echo "warning: crate publication step log unavailable in run $run attempt $attempt" >&2
        return 0
    fi
    log=$(unzip -p "$tmp/logs.zip" "$member")
    marker=$(sed -nE 's/^[^[:space:]]+[[:blank:]]+crate-publications ([0-9]+ [0-9]+ [0-9]+)\r?$/\1/p' <<<"$log")
    if [[ "$marker" != "$run $attempt "* ]] || ! valid_id "${marker#"$run $attempt "}"; then
        echo "warning: missing or ambiguous crate publication artifact ID in run $run attempt $attempt" >&2
        return 0
    fi
    fetch_artifact "$run" "$attempt" "$event" "${marker#"$run $attempt "}"
}

valid_id "$current_run"
valid_id "$current_attempt"
recorded_attempt=
if [[ -n "${CRATE_ARTIFACT:-}" ]]; then
    valid_id "${CRATE_ATTEMPT:-}"
    ((CRATE_ATTEMPT <= current_attempt))
    recorded_attempt=$CRATE_ATTEMPT
    fetch_artifact "$current_run" "$CRATE_ATTEMPT" "$current_event" "$CRATE_ARTIFACT"
fi
for ((attempt = 1; attempt < current_attempt; attempt++)); do
    [[ "$attempt" != "$recorded_attempt" ]] || continue
    recover_attempt "$current_run" "$attempt" "$current_event"
done

if [[ -n "$recover" ]]; then
    valid_id "$recover"
    [[ "$recover" != "$current_run" ]]
    details=$(gh api "$repo_api/runs/$recover")
    jq -e --arg repo "$repo" --arg run "$recover" '
        (.id | tostring) == $run and .path == ".github/workflows/release.yml" and
        .head_branch == "main" and .head_repository.full_name == $repo and .repository.full_name == $repo and
        .status == "completed" and (.event == "push" or .event == "workflow_dispatch")
    ' <<<"$details" >/dev/null
    prior_sha=$(jq -er '.head_sha | select(test("\\A[0-9a-f]{40}\\z"))' <<<"$details")
    git merge-base --is-ancestor "$prior_sha" HEAD
    prior_attempt=$(jq -er '.run_attempt' <<<"$details")
    prior_event=$(jq -er '.event' <<<"$details")
    valid_id "$prior_attempt"
    for ((attempt = 1; attempt <= prior_attempt; attempt++)); do
        recover_attempt "$recover" "$attempt" "$prior_event"
    done
fi
