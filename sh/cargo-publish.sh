#!/usr/bin/env bash
# Record receipts from the actual sender. See UPSTREAM.md, "release-plz does
# not report the uploaded crate digest".
set -euo pipefail

if [[ "${1:-}" != publish ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
for arg in "$@"; do
    if [[ "$arg" == --dry-run ]]; then exec "$CARGO_PUBLISH_BIN" "$@"; fi
done

# Cargo 1.98.1 sends its package/tmp-crate file directly. Keep a job-private
# build directory and clear its staging area before each publish so a stale
# package can never be mistaken for an upload from this invocation.
archive_dir="$CARGO_PUBLISH_BUILD_DIR/package/tmp-crate"
rm -f -- "$archive_dir"/*.crate
log="$CARGO_PUBLISH_BUILD_DIR/publish.log"
mkdir -p "$CARGO_PUBLISH_BUILD_DIR"
status=0
CARGO_BUILD_BUILD_DIR="$CARGO_PUBLISH_BUILD_DIR" "$CARGO_PUBLISH_BIN" "$@" 2>"$log" || status=$?
cat "$log" >&2
if ((status)); then exit "$status"; fi

record_publication() {
    local archive filename name version digest commit
    local archives=("$archive_dir"/*.crate)
    [[ ${#archives[@]} == 1 && -f "${archives[0]}" ]] || return 1
    archive=${archives[0]}
    filename=${archive##*/}
    [[ "$filename" =~ ^([a-zA-Z0-9_-]+)-([0-9]+[.][0-9]+[.][0-9]+[a-zA-Z0-9.+-]*)[.]crate$ ]] || return 1
    name=${BASH_REMATCH[1]}
    version=${BASH_REMATCH[2]}
    # Cargo prints Uploaded only after the registry accepted the upload.
    # Strip its forced ANSI colors before matching the full status line.
    local output uploaded
    output=$(sed -E $'s/\033\\[[0-9;]*m//g; s/^[[:blank:]]*//' "$log") || return 1
    uploaded="Uploaded $name v$version to registry \`crates-io\`"
    grep -Fxq "$uploaded" <<<"$output" || return 1
    digest=$(sha256sum <"$archive") || return 1
    commit=$(git rev-parse HEAD) || return 1
    jq -nc --arg commit "$commit" --arg name "$name" --arg version "$version" \
        --arg sha256 "${digest%% *}" '{$commit,$name,$version,$sha256}' >>"$CRATE_PUBLICATIONS"
}

shopt -s nullglob
if ! record_publication; then
    echo "warning: Cargo finished without a usable crates.io publication receipt" >&2
fi
