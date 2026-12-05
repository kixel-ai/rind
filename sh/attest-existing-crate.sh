#!/usr/bin/env bash
# Stage a crate already on crates.io for SLSA signing, for an upload whose
# signing failed: rebuild it with `cargo package` from the commit its archive
# names, which must be on main, and stage the registry archive only when the
# rebuild matches it byte for byte. A changed toolchain or a hand-packed
# archive does not match, and is refused.
set -euo pipefail

usage='usage: sh/attest-existing-crate.sh CRATE@VERSION SUBJECTS_DIRECTORY'
[[ $# == 2 ]] || { echo "$usage" >&2; exit 2; }
selection=$1
subjects=$2
name=${selection%%@*}
version=${selection#*@}
package="$name-$version"
cargo=${CARGO:-cargo}
if ! "$cargo" metadata --locked --no-deps --format-version 1 |
    jq -e --arg name "$name" '
        .packages | any(.name == $name and (.publish == null or .publish == ["crates-io"]))' >/dev/null; then
    echo "error: $name is not a publishable workspace crate" >&2
    exit 1
fi

work=$(mktemp -d)
cleanup() {
    if [[ -d "$work/source" ]]; then git worktree remove --force "$work/source"; fi
    rm -rf -- "$work"
}
trap cleanup EXIT
# Checks the index checksum, the bytes, and that the archive is clean.
digest=$("$(dirname "$0")/crate-subject.sh" "$selection" "$work/registry")
commit=$(tar -xzOf "$work/registry/$package.crate" "$package/.cargo_vcs_info.json" | jq -er .git.sha1)
if ! git merge-base --is-ancestor "$commit" HEAD 2>/dev/null; then
    echo "error: $selection was packaged from $commit, which is not on main" >&2
    exit 1
fi
git worktree add --quiet --detach "$work/source" "$commit"
CARGO_TARGET_DIR="$work/target" "$cargo" package --no-verify --registry crates-io \
    --manifest-path "$work/source/Cargo.toml" --package "$name" >&2
rebuilt=$(sha256sum <"$work/target/package/$package.crate")
if [[ "${rebuilt%% *}" != "$digest" ]]; then
    echo "error: rebuilding $selection at $commit does not reproduce the crates.io archive" >&2
    exit 1
fi
mkdir -p "$subjects"
mv -- "$work/registry/$package.crate" "$subjects/$package.crate"
