#!/usr/bin/env bash
# Model the server's separate step logs and immutable artifact API.
set -euo pipefail

scripts=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
cd "$fixture"
export FIXTURE="$fixture"
while IFS= read -r variable; do unset "$variable"; done < <(git rev-parse --local-env-vars)
git init -q --template=
git config user.name Test
git config user.email test@example.com
git config core.hooksPath .git/hooks
git commit -qm 'Before the release' --allow-empty --no-gpg-sign
export BEFORE
BEFORE=$(git rev-parse HEAD)
git commit -qm 'Original release' --allow-empty --no-gpg-sign
export RELEASE_COMMIT
RELEASE_COMMIT=$(git rev-parse HEAD)
git commit -qm 'Recovery dispatch' --allow-empty --no-gpg-sign

archive_receipt() {
    local id=$1 attempt=$2 crate=$3
    local file="crate-publications-$attempt.jsonl"
    jq -nc --arg commit "$RELEASE_COMMIT" --arg name "$crate" \
        '{$commit, $name, version: "1.0.0", sha256: ("a" * 64)}' >"$file"
    jq -nc --arg commit "$BEFORE" \
        '{$commit, name:"outside", version:"1.0.0", sha256:("b" * 64)}' >>"$file"
    zip -q "$id.zip" "$file"
}
archive_receipt 401 1 recovered
archive_receipt 501 1 partial
archive_receipt 502 2 retry

receipt_step='Record crate publication artifact'
make_logs() {
    local file=$1 run=$2 attempt=$3 artifact=$4
    mkdir -p "$file/Plz" "$file/Other"
    local slug="7_$receipt_step.txt"
    local stamp=2026-12-03T10:36:30.1234567Z
    printf '%s crate-publications %s %s %s\n' "$stamp" "$run" "$attempt" "$artifact" >"$file/Plz/$slug"
    # A fake receipt in Cargo output or a sibling job lacks the step identity.
    printf '%s crate-publications %s %s 999\n' "$stamp" "$run" "$attempt" >"$file/Plz/6_Release.txt"
    cp "$file/Plz/6_Release.txt" "$file/Other/$slug"
}
zip_logs() (cd "$1" && zip -q -r "$fixture/$1.zip" .)
make_logs standard 200 1 501
zip_logs standard
make_logs recovery 100 1 401
zip_logs recovery
make_logs duplicate 200 1 501
cat "duplicate/Plz/7_$receipt_step.txt" >>"duplicate/Plz/7_$receipt_step.txt.copy"
cat "duplicate/Plz/7_$receipt_step.txt.copy" >>"duplicate/Plz/7_$receipt_step.txt"
zip_logs duplicate
make_logs mismatch 200 2 501
zip_logs mismatch
make_logs unrecognized 200 1 501
mv "unrecognized/Plz/7_$receipt_step.txt" "unrecognized/Plz/8_$receipt_step.txt"
zip_logs unrecognized

mkdir bin
cat >bin/gh <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == api ]]
shift
if [[ "$1" == --paginate ]]; then shift; fi
endpoint=${1#repos/kixel-ai/rind/actions/}
case "$endpoint" in
    runs/*/attempts/1/jobs)
        run=${endpoint#runs/}
        run=${run%%/*}
        jq -nc --argjson run "$run" '
            {jobs: (["Plz", "Other"] | map({name: ., status: "completed",
                run_id: $run, run_attempt: 1, steps: [{name: "Record crate publication artifact",
                number: 7, conclusion: "success"}]}))}'
        ;;
    runs/200/attempts/1/logs)
        case "${LOG_CASE:-standard}" in
            expired) echo 'gh: Gone (HTTP 410)' >&2; exit 1 ;;
            temporary-failure) echo 'gh: Service Unavailable (HTTP 503)' >&2; exit 1 ;;
            *) cat "$FIXTURE/${LOG_CASE:-standard}.zip" ;;
        esac
        ;;
    runs/100/attempts/1/logs) cat "$FIXTURE/recovery.zip" ;;
    runs/100)
        jq -nc --arg sha "$RELEASE_COMMIT" --arg path "${RECOVERY_PATH:-.github/workflows/release.yml}" '
            {id: 100, $path, head_branch: "main", head_sha: $sha, status: "completed",
                run_attempt: 1, event: "push", repository: {full_name: "kixel-ai/rind"},
                head_repository: {full_name: "kixel-ai/rind"}}'
        ;;
    artifacts/401/zip|artifacts/501/zip|artifacts/502/zip)
        artifact=${endpoint#artifacts/}
        cat "$FIXTURE/${artifact%/zip}.zip"
        ;;
    artifacts/401|artifacts/501|artifacts/502)
        artifact=${endpoint#artifacts/}
        case "$artifact" in
            401) run=100 attempt=1 ;;
            501) run=200 attempt=1 ;;
            502) run=${WRONG_ARTIFACT_RUN:-200} attempt=2 ;;
        esac
        hash=$(sha256sum <"$FIXTURE/$artifact.zip")
        jq -nc --argjson id "$artifact" --argjson run "$run" --arg name "crate-publications-$attempt" \
            --arg digest "sha256:${hash%% *}" '{$id, $name, $digest, workflow_run:{id:$run}, expired:false}'
        ;;
    *) echo "unexpected GitHub request: $endpoint" >&2; exit 1 ;;
esac
EOF
chmod +x bin/gh
export PATH="$fixture/bin:$PATH" GITHUB_REPOSITORY=kixel-ai/rind GITHUB_RUN_ID=200 GITHUB_RUN_ATTEMPT=2
export GITHUB_EVENT_NAME=workflow_dispatch CRATE_ARTIFACT=502 CRATE_ATTEMPT=2 RECOVER=100

matrix=$("$scripts/fetch-crate-receipts.sh" | "$scripts/released-crates.sh")
jq -e '[.[] | [.run, .attempt, .event, .crates[].name]] == [
    ["100", "1", "push", "recovered"],
    ["200", "1", "workflow_dispatch", "partial"],
    ["200", "2", "workflow_dispatch", "retry"]
]' <<<"$matrix" >/dev/null

# A retry of another job can inherit the protected job's older outputs.
inherited=$(CRATE_ARTIFACT=501 CRATE_ATTEMPT=1 RECOVER='' "$scripts/fetch-crate-receipts.sh" | "$scripts/released-crates.sh")
jq -e '[.[] | [.run, .attempt, .crates[].name]] == [["200", "1", "partial"]]' <<<"$inherited" >/dev/null

for layout in duplicate mismatch unrecognized expired; do
    matrix=$(LOG_CASE=$layout CRATE_ARTIFACT='' CRATE_ATTEMPT='' RECOVER='' "$scripts/fetch-crate-receipts.sh" |
        "$scripts/released-crates.sh")
    [[ "$matrix" == '[]' ]]
done
if LOG_CASE=temporary-failure CRATE_ARTIFACT='' CRATE_ATTEMPT='' RECOVER='' \
    "$scripts/fetch-crate-receipts.sh" >wrong.jsonl 2>api-error.log; then exit 1; fi
grep -q 'HTTP 503' api-error.log
[[ ! -s wrong.jsonl ]]
if WRONG_ARTIFACT_RUN=201 "$scripts/fetch-crate-receipts.sh" >wrong.jsonl; then exit 1; fi
[[ ! -s wrong.jsonl ]]
if RECOVERY_PATH=.github/workflows/ci.yml CRATE_ARTIFACT='' CRATE_ATTEMPT='' GITHUB_RUN_ATTEMPT=1 \
    "$scripts/fetch-crate-receipts.sh" >wrong.jsonl; then exit 1; fi
[[ ! -s wrong.jsonl ]]

sha=$(git rev-parse HEAD)
provenance=$(GITHUB_SERVER_URL=https://github.com GITHUB_SHA="$sha" GITHUB_REF=refs/heads/main \
    GITHUB_WORKFLOW_REF=kixel-ai/rind/.github/workflows/release.yml@refs/heads/main \
    GITHUB_REPOSITORY_ID=11 GITHUB_REPOSITORY_OWNER_ID=22 RUNNER_ENVIRONMENT=github-hosted \
    BUILD_RUN_ID=100 BUILD_RUN_ATTEMPT=1 BUILD_EVENT_NAME=push \
    "$scripts/provenance.sh" "$RELEASE_COMMIT" refs/heads/main)
jq -e --arg sha "$sha" --arg release "$RELEASE_COMMIT" '
    .runDetails.metadata.invocationId == "https://github.com/kixel-ai/rind/actions/runs/100/attempts/1" and
    .buildDefinition.internalParameters.github.event_name == "push" and
    [.buildDefinition.resolvedDependencies[].digest.gitCommit] == [$sha, $release]
' <<<"$provenance" >/dev/null
