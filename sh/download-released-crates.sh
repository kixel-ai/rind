#!/usr/bin/env bash
# Download the subjects for one source commit. The attestation job signs the
# very files checked here against the publisher's receipts.
set -euo pipefail

commit=$1
directory=$2
mkdir "$directory"
pending="$directory/download"
trap 'rm -f "$pending"' EXIT

crates=$(jq -er '.[] | "\(.name) \(.version) \(.sha256)"')
while read -r name version expected; do
    package="$name-$version"
    curl --fail --silent --show-error --output "$pending" \
        "https://static.crates.io/crates/$name/$package.crate"
    actual=$(sha256sum <"$pending")
    if [[ "${actual%% *}" != "$expected" ]]; then
        echo "error: crates.io archive for $package does not match the publication receipt" >&2
        exit 1
    fi
    if ! tar -xzOf "$pending" "$package/.cargo_vcs_info.json" |
        jq -es --arg commit "$commit" '
            length == 1 and (.[0].git | .sha1 == $commit and ((has("dirty") | not) or .dirty == false))
        ' >/dev/null; then
        echo "error: crates.io archive for $package has missing, dirty, or mismatched VCS metadata" >&2
        exit 1
    fi
    mv "$pending" "$directory/$package.crate"
done <<<"$crates"
