#!/usr/bin/env bash
# Give a GitHub Actions job's later steps the environment of one of flake.nix's
# dev shells, its shell hook's changes included, so only this step evaluates
# the flake: `sh/export-dev-shell.sh [shell]`, by default the default shell.
# Later steps run under plain `shell: bash`. Run it after ./.github/actions/slot-mbx,
# whose Cargo shim the hook puts first on PATH.
set -euo pipefail

: "${GITHUB_ENV:?}" "${GITHUB_PATH:?}"
shell=${1:-default}

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
# Written to files, so a failed `nix develop` fails the step.
env -0 >"$scratch/before"
# shellcheck disable=SC2016 # The dev shell expands it.
nix develop ".#$shell" --command bash -c 'env -0 >"$1"' bash "$scratch/after"

declare -A before=()
while IFS= read -r -d '' entry; do
    before[${entry%%=*}]=${entry#*=}
done <"$scratch/before"

path=
delimiter=rind-dev-shell-$RANDOM$RANDOM$RANDOM
while IFS= read -r -d '' entry; do
    name=${entry%%=*} value=${entry#*=}
    case "$name" in
        PATH)
            path=$value
            continue
            ;;
        # `nix develop` deletes the directory these name when it exits.
        NIX_BUILD_TOP | TMPDIR | TEMPDIR | TMP | TEMP) continue ;;
        # What each shell sets for itself.
        PWD | OLDPWD | SHLVL | _) continue ;;
    esac
    [[ ! -v "before[$name]" || "${before[$name]}" != "$value" ]] || continue
    printf '%s<<%s\n%s\n%s\n' "$name" "$delimiter" "$value" "$delimiter" >>"$GITHUB_ENV"
done <"$scratch/after"

# The runner puts the last line of GITHUB_PATH first.
: "${path:?the dev shell set no PATH}"
IFS=: read -ra entries <<<"$path"
for ((i = ${#entries[@]} - 1; i >= 0; i--)); do
    [[ -z "${entries[i]}" ]] || printf '%s\n' "${entries[i]}" >>"$GITHUB_PATH"
done
