#!/usr/bin/env bash
# Print the Cargo package arguments for the crates a diff touches, plus every
# workspace crate depending on them, one argument per line.
#
# Usage: sh/select.sh CHANGED_FILE [ALL] [--lib|--no-dependents-on-low]
# A change outside any crate's directory (the root manifest, the lockfile,
# thirdparty/ test vectors, the hang bounds, the flake's toolchain) can reach
# every crate, so it selects --workspace, as does a non-empty ALL. --lib keeps
# only the crates with a library, which `cargo test --doc` requires. --no-dependents-on-low, for
# `just check`, keeps only rind-tests among rind's dependents when the diff
# leaves rind alone and changes rind-low only under rind-low/src/low/, outside
# the CPU dispatch every primitive shares: that code is internal, so rind's
# own tests cover it, and `just ci` still runs the dependents.
set -euo pipefail

usage="usage: sh/select.sh CHANGED_FILE [ALL] [--lib|--no-dependents-on-low]"
changed=${1:?$usage}
all=${2:-}
mode=${3:-}
if [[ $# -gt 3 || (-n "$mode" && "$mode" != --lib && "$mode" != --no-dependents-on-low) ]]; then
    echo "$usage" >&2
    exit 2
fi

if [[ -n "$all" ]]; then
    echo --workspace
    exit
fi

root=$(git rev-parse --show-toplevel)
metadata=$(cargo metadata --format-version 1 --no-deps --locked)

# Each member's directory, relative to the root, and its name.
declare -A dirs=()
while IFS=$'\t' read -r dir name; do
    dirs[$dir]=$name
done < <(jq -r --arg root "$root/" '.packages[] | [(.manifest_path | ltrimstr($root) | rtrimstr("/Cargo.toml")), .name] | @tsv' <<<"$metadata")

declare -A selected=()
while IFS= read -r path; do
    # The innermost crate directory holding the path, so a nested crate is
    # selected rather than its parent.
    dir=${path%/*}
    while [[ "$dir" == */* && -z "${dirs[$dir]:-}" ]]; do
        dir=${dir%/*}
    done
    if [[ "$path" == */* && -n "${dirs[$dir]:-}" ]]; then
        selected[${dirs[$dir]}]=1
    elif grep -qE '^(thirdparty/|Cargo\.(toml|lock)$|\.rustfmt(\.unstable)?\.toml$|clippy\.toml$|\.config/nextest\.toml$|flake\.(nix|lock)$)' <<<"$path"; then
        echo --workspace
        exit
    fi
done <"$changed"

# Include the same cross-package source directories as the queue. These
# inputs are directories, so a changed file matches by prefix.
consumers=$(python3 - "$changed" <<'PYTHON'
import sys, tomllib

with open("quest.toml", "rb") as manifest:
    inputs = tomllib.load(manifest)["tests"]["rs"]["unit_inputs"]
with open(sys.argv[1]) as changes:
    paths = changes.read().splitlines()
for name, dirs in inputs.items():
    if any(path.startswith(tuple(dirs)) for path in paths):
        print(name)
PYTHON
)
for name in $consumers; do
    selected[$name]=${selected[$name]:-2}
done

# Add workspace dependents until nothing new appears: each edge is a
# dependency, its dependent, and whether only the dependent's tests use it.
# A crate selected only for its tests changes no library its own dependents
# link, so they are not selected through it.
edges=$(jq -r '.packages[] | .name as $n | .dependencies[] | select(.path != null) | [.name, $n, (.kind // "normal")] | @tsv' <<<"$metadata")
if [[ "$mode" == --no-dependents-on-low ]] && grep -q '^rind-low/' "$changed" &&
    ! grep -q '^rind/' "$changed" &&
    ! grep '^rind-low/' "$changed" | grep -qvE '^rind-low/src/low/' &&
    ! grep -qE '^rind-low/src/low/((mod|entry|cpu|mcdt|mcdt_none|macros|abi|inline_assembly_safety)\.rs|abi/.+|[^/]+/(mod|cpu)\.rs)$' "$changed"; then
    edges=$(awk '$1 != "rind" || $2 == "rind-tests"' <<<"$edges")
fi
grew=1
while [[ -n "$grew" ]]; do
    grew=
    while IFS=$'\t' read -r dep dependent kind; do
        # 1 when the crate's library changes, 2 when only its tests do.
        reach=1
        [[ "$kind" != dev ]] || reach=2
        if [[ "${selected[$dep]:-}" == 1 && "${selected[$dependent]:-3}" -gt "$reach" ]]; then
            selected[$dependent]=$reach
            grew=1
        fi
    done <<<"$edges"
done

libs=$(jq -r '.packages[] | select(any(.targets[]; .kind | index("lib"))) | .name' <<<"$metadata")
for name in "${!selected[@]}"; do
    if [[ "$mode" != --lib ]] || grep -qxF "$name" <<<"$libs"; then
        printf -- '-p\n%s\n' "$name"
    fi
done
