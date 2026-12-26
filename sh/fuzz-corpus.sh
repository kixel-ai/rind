#!/usr/bin/env bash
# Restore each target's newest saved corpus from a trusted main run. A
# filtered dispatch can have a newer corpus for just some of the targets.
# Artifacts outlive the Actions cache's seven days between weekly runs.
#
# Usage: sh/fuzz-corpus.sh PREFIX DIR TARGET...
# Needs GH_TOKEN with actions: read and GITHUB_REPOSITORY.
set -euo pipefail

prefix=${1:?expected artifact prefix}
dir=${2:?expected corpus root}
shift 2
: "${1:?expected at least one target}" "${GITHUB_REPOSITORY:?}"

pending=("$@")
for target; do
    mkdir -p "$dir/$target"
done

# The old single-primitive artifacts use exactly the same payloads.
# Prefix each with its selector in symmetric_kdf.rs, once per backend.
primitives=(sha2 sha3 hkdf pbkdf2 legacy aes_cbc key_wrap xchacha sealer cipher aead xwing argon2)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

# Only a scheduled or dispatched run on main in this repository runs main's own
# workflow files, so only its artifacts are trusted. Matching on the
# artifact's branch alone would also take one from any workflow a fork's pull
# request ran from a branch named main.
repo_id=$(gh api "repos/$GITHUB_REPOSITORY" --jq .id)
runs=$(for file in weekly.yml fuzz.yml; do
    gh api "repos/$GITHUB_REPOSITORY/actions/workflows/$file/runs?branch=main&per_page=100" --jq "
        .workflow_runs[]
        | select((.event == \"schedule\" or .event == \"workflow_dispatch\")
            and .head_repository.id == $repo_id)
        | {id, created_at}" || exit
done | jq -rs 'sort_by(.created_at) | reverse[].id')

for run in $runs; do
    names=$(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run/artifacts?per_page=100" \
        --paginate --jq '.artifacts[] | select(.expired | not) | .name')
    has() { grep -Fxq "$prefix-$1" <<<"$names"; }
    download() { gh run download "$run" --repo "$GITHUB_REPOSITORY" --name "$prefix-$1" --dir "$2"; }

    # Portable runs save one archive with a subdirectory per selected target.
    batch=$scratch/$run
    if has batch; then
        download batch "$batch"
    fi
    missing=()
    for target in "${pending[@]}"; do
        if [[ -d $batch/$target ]]; then
            cp -r "$batch/$target/." "$dir/$target/"
        elif has "$target"; then
            download "$target" "$dir/$target"
        elif [[ $target == symmetric_kdf ]]; then
            for selector in "${!primitives[@]}"; do
                old=${primitives[selector]}
                has "$old" || continue
                download "$old" "$scratch/$old"
                for file in "$scratch/$old"/*; do
                    { printf %b "\\x$(printf %02x "$selector")"; cat "$file"; } >"$dir/$target/$old-${file##*/}"
                done
                unset 'primitives[selector]'
            done
            if ((${#primitives[@]})); then
                missing+=("$target")
            fi
        else
            missing+=("$target")
        fi
    done
    ((${#missing[@]})) || break
    pending=("${missing[@]}")
done
