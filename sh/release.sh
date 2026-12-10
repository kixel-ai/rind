#!/usr/bin/env bash
# Open or update the release PR, then publish a release PR that landed since
# BEFORE.
#
# Usage: sh/release.sh [BEFORE]
# release-plz publishes only when HEAD is a release PR's commit (release_always
# = false), but the merge queue can land several squash commits in quick
# succession, so other PRs can follow the release PR onto `main`. Each commit `main` gained since BEFORE gets its
# own `release-plz release`, which publishes from that commit only when it is
# the release PR's, keeping later PRs out of the release. Without BEFORE, only
# HEAD is considered.
set -euo pipefail

before=${1:-}
: "${GITHUB_TOKEN:?GITHUB_TOKEN is required}"

release-plz release-pr --git-token "$GITHUB_TOKEN"

cargo_wrapper=()
publish_dir=
if [[ -n "${CRATE_SUBJECTS:-}" ]]; then
    publish_dir=$(mktemp -d)
    export CARGO_PUBLISH_BIN
    CARGO_PUBLISH_BIN=$(command -v "${CARGO:-cargo}")
    # The publish loop checks out older release commits.
    install -m 755 sh/cargo-publish.sh "$publish_dir/cargo"
    install -m 755 sh/crate-subject.sh "$publish_dir/crate-subject.sh"
    # The wrapper also comes first on PATH, so a release-plz that runs `cargo`
    # from PATH instead of honoring CARGO still stages what it publishes. The
    # wrapper runs the absolute CARGO_PUBLISH_BIN, never PATH's `cargo`.
    cargo_wrapper=(env "CARGO=$publish_dir/cargo" "PATH=$publish_dir:$PATH")
fi

# Record that the job cannot vouch for every crate this commit's release-plz
# run uploaded. .github/workflows/release.yml attests the staged subjects
# first, then fails on the marker.
unaccounted() {
    local marker
    mkdir -p "$CRATE_SUBJECTS"
    marker=$(mktemp "$CRATE_SUBJECTS/.missing.XXXXXX")
    printf '%s\n' "$@" >"$marker"
    printf 'error: %s\n' "$1" >&2
}

# Check the packages release-plz reports releasing from COMMIT against the
# archives sh/cargo-publish.sh staged, an independent check on the wrapper:
# a crate uploaded without it has no verified archive. release-plz reports
# Git-only releases too, so only the commit's crates.io packages count.
# Registry presence is never taken as provenance; only a staged archive is.
reconcile() {
    local commit=$1 status=$2 report=$3 publishable releases name version
    # As sh/cargo-publish.sh selects them, less the packages .release-plz.toml
    # keeps off the registry.
    if ! publishable=$("$CARGO_PUBLISH_BIN" metadata --format-version 1 --no-deps --locked |
        jq -ec --argjson config "$(yq -o=json . .release-plz.toml 2>/dev/null || echo '{}')" '
            def setting($name; $key; $default):
                ([$config.package[]? | select(.name == $name and has($key)) | .[$key]] +
                    [$config.workspace // {} | select(has($key)) | .[$key]] + [$default])[0];
            [.packages[] |
                select((.publish == null or .publish == ["crates-io"]) and
                    setting(.name; "git_only"; false) != true and
                    setting(.name; "publish"; true) != false) |
                {key: .name, value: .version}] | from_entries'); then
        unaccounted "could not list the crates.io packages of $commit to reconcile release-plz's report"
        return
    fi
    if ((status != 0)); then
        # release-plz reports nothing after a failure, so a crate it uploaded
        # before failing could have bypassed the wrapper unseen.
        unaccounted "release-plz release failed at $commit before reporting what it published," \
            "so a crate it uploaded outside sh/cargo-publish.sh cannot be ruled out." \
            "Check these crates.io packages and attest any published with .github/workflows/crate-attest.yml:" \
            "$(jq -r 'to_entries[] | "  \(.key)@\(.value)"' <<<"$publishable")"
        return
    fi
    # Exactly one JSON report: missing or malformed output is not an empty
    # release.
    if ! releases=$(jq -cs '
        if length == 1 and (.[0].releases | type) == "array" and
            all(.[0].releases[]; (.package_name | type) == "string" and (.version | type) == "string")
        then [.[0].releases[] | [.package_name, .version]] | unique | .[] else error end' \
        <"$report" 2>/dev/null); then
        unaccounted "release-plz release at $commit gave no parseable --output json report, so its uploads cannot be reconciled"
        return
    fi
    while IFS=$'\t' read -r name version; do
        [[ -n "$name" ]] || continue
        if ! jq -e --arg name "$name" 'has($name)' <<<"$publishable" >/dev/null; then
            # Not a crates.io package here, so a Git-only release, unless it
            # names no package of the workspace at all.
            if ! "$CARGO_PUBLISH_BIN" metadata --format-version 1 --no-deps --locked |
                jq -e --arg name "$name" 'any(.packages[]; .name == $name)' >/dev/null; then
                unaccounted "release-plz reported releasing $name@$version at $commit, which is no package of that commit"
            fi
        elif [[ ! -f "$CRATE_SUBJECTS/$name-$version.crate" ]]; then
            unaccounted "release-plz reported publishing $name@$version at $commit, but sh/cargo-publish.sh staged no verified archive for it"
        fi
    done < <(jq -r '@tsv' <<<"$releases")
}

range=(--max-count=1 HEAD)
[[ -z "$before" ]] || range=("$before..HEAD")
# First parents only: an upstream merge is one commit of `main`, not every
# graviola commit it brings in.
commits=$(git rev-list --first-parent --reverse "${range[@]}")

start=$(git symbolic-ref --quiet --short HEAD || git rev-parse HEAD)
report=$(mktemp)
restore_checkout() {
    if [[ -n "$publish_dir" ]]; then rm -rf -- "$publish_dir"; fi
    rm -f -- "$report"
    git checkout --quiet "$start"
}
trap restore_checkout EXIT
for commit in $commits; do
    git checkout --quiet --detach "$commit"
    status=0
    "${cargo_wrapper[@]}" release-plz release --git-token "$GITHUB_TOKEN" --output json >"$report" || status=$?
    cat -- "$report"
    if [[ -n "$publish_dir" ]]; then reconcile "$commit" "$status" "$report"; fi
    if ((status != 0)); then exit "$status"; fi
done
