#!/usr/bin/env bash
# Exercise the workflow's shell steps with synthetic Cargo, registry and signer.
set -euo pipefail

scripts=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ "${1:-}" != --isolated ]]; then
    fixture=$(mktemp -d)
    trap 'rm -rf -- "$fixture"' EXIT
    env -i PATH="$PATH" LC_ALL=C CARGO_HOME="$fixture/cargo-home" \
        GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_TERMINAL_PROMPT=0 \
        bash "$scripts/test-release-attestation.sh" --isolated "$fixture"
    exit
fi
export FIXTURE=$2
workflow="$scripts/../.github/workflows/release.yml"
cd "$FIXTURE"
mkdir sh bin registry
cp "$scripts"/{release,cargo-publish,crate-subject,crate-provenance,provenance,attest-existing-crate}.sh sh/
git init -q --template=
git add sh
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release base' --no-gpg-sign
export BEFORE
BEFORE=$(git rev-parse HEAD)
git -c user.name=Test -c user.email=test@example.com commit -qm 'Release' --allow-empty --no-gpg-sign
export RELEASE_COMMIT
RELEASE_COMMIT=$(git rev-parse HEAD)
git -c user.name=Test -c user.email=test@example.com commit -qm 'Workflow checkout' --allow-empty --no-gpg-sign
export GITHUB_SHA
GITHUB_SHA=$(git rev-parse HEAD)
export PATH="$FIXTURE/bin:$PATH" GITHUB_TOKEN=synthetic-app
export GITHUB_REPOSITORY=fixture/repo GITHUB_SERVER_URL=https://github.com
export GITHUB_REF=refs/heads/main GITHUB_WORKFLOW_REF=fixture/repo/.github/workflows/release.yml@refs/heads/main
export GITHUB_REPOSITORY_ID=11 GITHUB_REPOSITORY_OWNER_ID=21 GITHUB_EVENT_NAME=workflow_dispatch
export GITHUB_RUN_ID=100 GITHUB_RUN_ATTEMPT=2 RUNNER_ENVIRONMENT=github-hosted
export RUNNER_TEMP="$FIXTURE/run" GITHUB_OUTPUT="$FIXTURE/output"
export CRATE_SUBJECTS="$RUNNER_TEMP/release-crates"

archive() {
    local name=$1 dirty=$2 digest
    mkdir -p "contents/$name-1.0.0"
    jq -nc --arg sha1 "$RELEASE_COMMIT" --argjson dirty "$dirty" '{git: {$sha1, $dirty}}' \
        >"contents/$name-1.0.0/.cargo_vcs_info.json"
    tar -czf "registry/$name-1.0.0.crate" -C contents "$name-1.0.0"
    digest=$(sha256sum <"registry/$name-1.0.0.crate")
    jq -nc --arg name "$name" --arg cksum "${digest%% *}" '{$name, vers: "1.0.0", $cksum}' >"registry/$name"
}
for name in clean manual indexed-late wrong-digest missing; do archive "$name" false; done
archive dirty true
printf 'different bytes\n' >>registry/wrong-digest-1.0.0.crate
rm registry/missing

cat >bin/cargo <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_TOKEN:-synthetic-app}" == synthetic-app && ! -v CARGO_REGISTRY_TOKEN && ! -v ACTIONS_ID_TOKEN_REQUEST_TOKEN ]]
case "$1" in
    metadata)
        jq -nc '{packages: [("clean","manual","later-failure","indexed-late","wrong-digest","missing","dirty") |
            {name: ., version: "1.0.0", publish: null}]}'
        ;;
    publish)
        for arg in "$@"; do [[ "$arg" != --dry-run ]] || exit 0; done
        [[ "${4:-}" == --package && "${6:-}" == --registry && "${7:-}" == crates-io ]]
        case "$5" in
            manual) echo 'error: crate version `1.0.0` is already uploaded' >&2; exit 101 ;;
            later-failure) echo 'error: registry rejected a later publish' >&2; exit 101 ;;
            indexed-late) echo 'error: index check failed after upload' >&2; exit 101 ;;
        esac
        echo "$5" >>"$FIXTURE/cargo-success"
        ;;
    *) exit 1 ;;
esac
SCRIPT
cat >bin/release-plz <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$2" == --git-token && "$3" == synthetic-app ]]
[[ "$1" != release-pr ]] || exit 0
[[ "$(git rev-parse HEAD)" == "$RELEASE_COMMIT" ]] || exit 0
case "$ATTEMPT" in
    noop) ;;
    partial)
        "$CARGO" publish --manifest-path Cargo.toml --package manual --dry-run
        "$CARGO" publish --manifest-path Cargo.toml --package clean
        "$CARGO" publish --manifest-path Cargo.toml --package later-failure
        ;;
    manual)
        # release-plz skips a concurrent upload when the registry reports
        # that this exact version already exists.
        status=0
        "$CARGO" publish --manifest-path Cargo.toml --package manual 2>"$FIXTURE/manual-publish.log" || status=$?
        [[ "$status" == 101 ]]
        grep -Fq 'crate version `1.0.0` is already uploaded' "$FIXTURE/manual-publish.log"
        ;;
    *) "$CARGO" publish --manifest-path Cargo.toml --package "$ATTEMPT" ;;
esac
SCRIPT
cat >bin/curl <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "${GITHUB_TOKEN:-synthetic-app}" == synthetic-app && ! -v GH_TOKEN && ! -v ACTIONS_RUNTIME_TOKEN ]]
case "${*: -1}" in
    https://index.crates.io/*)
        cat "$FIXTURE/registry/$(basename "${!#}")"
        ;;
    https://static.crates.io/crates/*)
        [[ "${*: -3:1}" == --output ]]
        cp "$FIXTURE/registry/$(basename "${!#}")" "${*: -2:1}"
        ;;
    *) exit 2 ;;
esac
SCRIPT
cat >bin/nix <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == develop && "$2" == --command ]]
shift 2
exec "$@"
SCRIPT
cat >bin/just <<'SCRIPT'
#!/usr/bin/env bash
set -euo pipefail
[[ "$1" == release ]]
exec sh/release.sh "$2"
SCRIPT
chmod +x bin/*

run_step() {
    yq -er ".jobs.release.steps[] | select(.name == \"$1\") | .run" "$workflow" >"$FIXTURE/step.sh"
    bash -eo pipefail "$FIXTURE/step.sh"
}

# Check the workflow routes earlier subjects to the signer after failure, and
# that neither the failed publish nor a failed signer is made nonfatal.
steps=$(yq -o=json '.jobs.release.steps' "$workflow")
jq -e '
    any(.[]; .id == "crate-subjects" and
        (.if | contains("steps.publish.outcome") and contains("failure") and contains("!cancelled()"))) and
    any(.[]; .id == "publish" and .["continue-on-error"] != true) and
    any(.[]; .name == "Attest published crates" and .["continue-on-error"] != true and
        (.if | contains("steps.crate-subjects.outputs.present") and contains("!cancelled()")) and
        (.with["subject-path"] == "${{ runner.temp }}/release-crates/*.crate"))
' <<<"$steps" >/dev/null

simulate_release() {
    local publish_status=0 attest_status=0
    mkdir -p "$RUNNER_TEMP"
    : >"$GITHUB_OUTPUT"
    run_step Release || publish_status=$?
    [[ "$(git rev-parse HEAD)" == "$GITHUB_SHA" ]] || return
    run_step 'Describe staged crate builds' || return
    if grep -qx present=true "$GITHUB_OUTPUT"; then
        printf '%s\n' "$CRATE_SUBJECTS"/*.crate >"$FIXTURE/signer-input"
        attest_status=${SIGNER_EXIT:-0}
    fi
    ((publish_status == 0)) || return "$publish_status"
    return "$attest_status"
}

status=0
ATTEMPT=partial simulate_release 2>partial.log || status=$?
[[ "$status" == 101 ]]
grep -Fq 'registry rejected a later publish' partial.log
[[ "$(cat signer-input)" == "$CRATE_SUBJECTS/clean-1.0.0.crate" ]]
[[ "$(cat cargo-success)" == clean ]]
if grep -qx completed=true "$GITHUB_OUTPUT"; then exit 1; fi
cmp registry/clean-1.0.0.crate "$CRATE_SUBJECTS/clean-1.0.0.crate"
jq -e --arg run "$GITHUB_SHA" --arg commit "$RELEASE_COMMIT" '
    .buildDefinition.resolvedDependencies |
    [.[].digest.gitCommit] == [$run, $commit]' "$RUNNER_TEMP/crate-provenance.json" >/dev/null
jq -e --arg commit "$RELEASE_COMMIT" '.buildDefinition.externalParameters.crateSources ==
    {"clean-1.0.0.crate": $commit}' "$RUNNER_TEMP/crate-provenance.json" >/dev/null

for attempt in noop manual indexed-late wrong-digest missing dirty; do
    rm -r -- "$RUNNER_TEMP"
    rm -f -- signer-input
    status=0
    ATTEMPT="$attempt" simulate_release 2>"$attempt.log" || status=$?
    case "$attempt" in
        noop | manual) [[ "$status" == 0 ]] ;;
        indexed-late) [[ "$status" == 101 ]] ;;
        *) [[ "$status" == 1 ]]; grep -Fq "could not prepare its attestation" "$attempt.log" ;;
    esac
    [[ ! -e signer-input && ! -s "$RUNNER_TEMP/crate-provenance.json" ]]
done

rm -r -- "$RUNNER_TEMP"
status=0
ATTEMPT=clean SIGNER_EXIT=1 simulate_release || status=$?
[[ "$status" == 1 && -f signer-input ]]
grep -qx completed=true "$GITHUB_OUTPUT"

# The recovery path checks the immutable registry digest and describes the
# current verification attempt, even when the earlier upload exited nonzero.
export CRATE=indexed-late@1.0.0 BEFORE=
unset GITHUB_TOKEN
rm -f cargo-success
run_step 'Verify an already published crate'
[[ ! -e cargo-success ]]
cmp registry/indexed-late-1.0.0.crate "$RUNNER_TEMP/attest-only/indexed-late-1.0.0.crate"
jq -e --arg run 'https://github.com/fixture/repo/actions/runs/100/attempts/2' \
    --arg sha "$(jq -r .cksum registry/indexed-late)" '
    . == {crate: "indexed-late@1.0.0", registry: "https://crates.io",
        digest: {sha256: $sha}, verificationRun: $run}' "$RUNNER_TEMP/crate-verification.json" >/dev/null
if CRATE=wrong-digest@1.0.0 run_step 'Verify an already published crate' 2>/dev/null; then exit 1; fi
if CRATE=unknown@1.0.0 run_step 'Verify an already published crate' 2>/dev/null; then exit 1; fi
if BEFORE=abc run_step 'Verify an already published crate' >/dev/null; then exit 1; fi
