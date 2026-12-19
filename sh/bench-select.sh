#!/usr/bin/env bash
# Print the bench targets of ROW, space-separated, that a dispatched `bench`
# run asked for in $BENCHES, or all of ROW when BENCHES is empty. An empty ROW
# stands for every rind-bench target. A name in BENCHES that is no rind-bench
# target fails the run, so a typo never measures nothing.
#
# Usage: BENCHES='aes_gcm sha2' sh/bench-select.sh 'ROW' [PACKAGE]
set -euo pipefail

if [[ $# -lt 1 || $# -gt 2 ]]; then
    echo "usage: BENCHES='NAME...' sh/bench-select.sh 'ROW' [PACKAGE]" >&2
    exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Captured first: a failure inside `< <(...)` would leave the list empty.
metadata=$(cargo metadata --format-version 1 --no-deps --locked)
targets() {
    jq -r --arg package "$1" '.packages[] | select(.name == $package).targets[] | select(.kind == ["bench"]).name' <<<"$metadata"
}
targets=$(targets rind-bench)
available=$(targets "${2:-rind-bench}")
mapfile -t all <<<"$targets"
if [[ -z $targets ]]; then
    echo "sh/bench-select.sh: found no rind-bench bench targets" >&2
    exit 1
fi
read -ra row <<<"$1"
((${#row[@]})) || row=("${all[@]}")
read -ra want <<<"${BENCHES:-}"

for name in "${want[@]}"; do
    if ! printf '%s\n' "${all[@]}" | grep -qxF -- "$name"; then
        echo "sh/bench-select.sh: rind-bench has no bench target '$name'" >&2
        exit 1
    fi
done

selected=()
for name in "${row[@]}"; do
    grep -qxF -- "$name" <<<"$available" || continue
    if ((${#want[@]} == 0)) || printf '%s\n' "${want[@]}" | grep -qxF -- "$name"; then
        selected+=("$name")
    fi
done
echo "${selected[*]}"
