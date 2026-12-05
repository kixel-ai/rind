#!/usr/bin/env bash
# Stage each successful publish for attestation in the same job. See UPSTREAM.md,
# "release-plz does not report the uploaded crate digest".
set -euo pipefail

if [[ "${1:-}" != publish ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
for arg in "$@"; do
    if [[ "$arg" == --dry-run ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
done

# release-plz selects one package and its manifest. Reject other publish
# targets before invoking Cargo, since their checksums are not on crates.io.
args=("$@")
shift
manifest=''
name=''
registry=(--registry crates-io)
while (($#)); do
    case "$1" in
        --manifest-path) manifest=${2:?missing manifest path}; shift ;;
        --package) name=${2:?missing package name}; shift ;;
        --registry)
            [[ "${2:-}" == crates-io ]] || { echo 'error: expected crates.io' >&2; exit 2; }
            registry=()
            shift
            ;;
        --index | --index=* | --registry=* | --workspace | --all | --allow-dirty)
            echo "error: unsupported cargo publish argument $1" >&2
            exit 2
            ;;
    esac
    shift
done
: "${manifest:?expected release-plz to select a manifest}" "${name:?expected release-plz to select a package}"
version=$("$CARGO_PUBLISH_BIN" metadata --format-version 1 --no-deps --locked --manifest-path "$manifest" |
    jq -er --arg name "$name" '
        [.packages[] | select(.name == $name and (.publish == null or .publish == ["crates-io"]))] |
        if length == 1 then .[0].version else empty end')
commit=$(git rev-parse --verify HEAD)

# Cargo succeeds only after the publish API accepted this immutable version.
# Its output archive is private, so fetch the exact version and check its
# canonical archive against the index. A Cargo error bypasses staging.
"$CARGO_PUBLISH_BIN" "${args[@]}" "${registry[@]}"
if ! "$(dirname "$0")/crate-subject.sh" "$name@$version" "$CRATE_SUBJECTS" "$commit" >/dev/null; then
    echo "error: published $name@$version but could not prepare its attestation" >&2
    exit 1
fi
