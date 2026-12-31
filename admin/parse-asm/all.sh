#!/usr/bin/env bash
# Runs the drivers here, which each write rind's copies of some of
# s2n-bignum's routines, several at once, from rind's fork of it, which
# `admin/upstream s2n-bignum-fork` checks out.
#
# Usage: admin/parse-asm/all.sh [<driver>...]
#
# `p256` names driver.p256.py; without a name, every driver runs. Each writes
# files no other does. PARSE_ASM_JOBS sets how many run at once, by default one
# for each CPU. A driver's output is printed whole, in the order named, once
# all have run, and the script fails if any driver did. Run it in the flake's
# `regenerate` dev shell: `just parse-asm`.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
../upstream s2n-bignum-fork

jobs=${PARSE_ASM_JOBS:-$(getconf _NPROCESSORS_ONLN)}
if [[ ! $jobs =~ ^[1-9][0-9]*$ ]]; then
    echo "admin/parse-asm/all.sh: PARSE_ASM_JOBS must be a positive integer, not '$jobs'" >&2
    exit 2
fi
all=()
for file in driver.*.py; do
    # driver.py, which the drivers import, does not match.
    file=${file#driver.}
    all+=("${file%.py}")
done
for name in "$@"; do
    if [[ $'\n'$(printf '%s\n' "${all[@]}")$'\n' != *$'\n'"$name"$'\n'* ]]; then
        echo "admin/parse-asm/all.sh: no driver '$name'; pick from: ${all[*]}" >&2
        exit 2
    fi
done
names=("${all[@]}")
if (($#)); then
    # Named twice, a driver would race itself for its files.
    mapfile -t names < <(printf '%s\n' "$@" | awk '!seen[$0]++')
fi

logs=$(mktemp -d)
trap 'rm -rf "$logs"' EXIT
# xargs exits nonzero if any driver does, having run them all.
status=0
# shellcheck disable=SC2016
printf '%s\n' "${names[@]}" | LOGS=$logs xargs -P "$jobs" -I{} sh -c '
    python3 "driver.$1.py" >"$LOGS/$1.out" 2>"$LOGS/$1.err" || { touch "$LOGS/$1.failed"; exit 1; }' _ {} || status=1
for name in "${names[@]}"; do
    cat "$logs/$name.out"
    cat "$logs/$name.err" >&2
    if [[ -e $logs/$name.failed ]]; then
        echo "admin/parse-asm/all.sh: driver.$name.py failed" >&2
    fi
done
if ((status == 0)); then
    python3 flat.py "${names[@]}"
fi
exit "$status"
