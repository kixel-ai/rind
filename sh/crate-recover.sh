#!/usr/bin/env bash
# Stage the uploads an earlier attempt of this run recorded, so a rerun signs
# what that attempt published but did not sign. Each record's archive is
# fetched again and checked against the publisher's digest and commit; one
# that fails leaves a marker that fails the job.
set -euo pipefail

usage='usage: sh/crate-recover.sh RECORDS_DIRECTORY SUBJECTS_DIRECTORY'
records=${1:?$usage}
subjects=${2:?$usage}
shopt -s nullglob
mkdir -p "$subjects"
for record in "$records"/*.json; do
    if ! fields=$(jq -er '[.crate, .commit, .digest] | map(strings) |
            if length == 3 then join(" ") else empty end' "$record"); then
        printf 'error: unreadable publication record %s\n' "${record##*/}" >"$(mktemp "$subjects/.missing.XXXXXX")"
        continue
    fi
    read -r crate commit digest <<<"$fields"
    package="${crate%%@*}-${crate#*@}"
    [[ ! -e "$subjects/$package.crate" ]] || continue
    marker=$(mktemp "$subjects/.missing.XXXXXX")
    printf 'Recovering crate attestation for %s\n' "$crate" >"$marker"
    if "$(dirname "$0")/crate-subject.sh" "$crate" "$subjects" "$commit" "$digest" >>"$marker" 2>&1; then
        rm -- "$marker"
    fi
done
