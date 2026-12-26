#!/usr/bin/env bash
# Check that every job has a time limit and that alert.yml watches every
# workflow whose failure would otherwise go unseen.
# Usage: sh/alert.sh check
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
workflows=.github/workflows

# A workflow's name when a failure there would otherwise go unseen: it runs
# outside a pull request (whose failure shows on the PR), outside a queue
# candidate (whose failure goes to the queue watcher and fixer), outside a
# caller (whose run reports it), and outside a manual dispatch (whose
# dispatcher is watching it). A workflow without a name can't be listed in
# alert.yml, so it is an error rather than a skip.
# shellcheck disable=SC2016 # A jq program, not a shell expansion.
alertable='
    (.on | if type == "string" then [.]
        elif type == "array" then .
        elif type == "object" then keys
        else error("cannot read on:") end) as $triggers
    | ((.on | type == "object")
        and (.on.push | type == "object")
        and ((.on.push | keys) - ["branches", "paths", "paths-ignore"] == [])
        and (.on.push.branches | type == "array" and length > 0 and all(type == "string" and startswith("quest-queue/")))) as $queue_push
    | ($triggers - (["pull_request", "pull_request_target", "merge_group", "workflow_call", "workflow_dispatch"]
        + (if $queue_push then ["push"] else [] end))) as $alert_triggers
    | if $alert_triggers == [] then empty
    elif (.name | type) != "string" or .name == "" then error("no top-level name:")
    else .name end'

check() {
    local file name expected=() watched missing
    shopt -s nullglob
    for file in "$workflows"/*.yml "$workflows"/*.yaml; do
        # Reusable workflow calls take their limits from the called jobs.
        # azure-bench-workflow sizes bench on migration.
        case ${file##*/} in
            bench.yml) ;;
            *)
                missing=$(yq '.jobs | to_entries | .[] | select(.value.uses == null and .value.timeout-minutes == null) | .key' "$file")
                if [[ -n "$missing" ]]; then
                    echo "$file: missing job timeout-minutes: $missing" >&2
                    return 1
                fi
                ;;
        esac
        # Watching itself would be a trigger loop.
        [[ ! "$file" =~ /alert\.ya?ml$ ]] || continue
        if ! name=$(yq -o=json . "$file" | jq -r "$alertable"); then
            echo "sh/alert.sh: cannot classify $file" >&2
            return 2
        fi
        [[ -z "$name" ]] || expected+=("$name")
    done
    watched=$(yq '.on.workflow_run.workflows[]' "$workflows/alert.yml")

    if diff -u --label expected --label alert.yml \
        <(printf '%s\n' "${expected[@]}" | sort -u) <(sort -u <<<"$watched") >&2; then
        echo "alert.yml watches all ${#expected[@]} alertable workflows"
    else
        echo "alert.yml's workflow list is out of sync with $workflows/" >&2
        return 1
    fi
}

case "${1:-}" in
    check) check ;;
    *)
        echo "usage: sh/alert.sh check" >&2
        exit 2
        ;;
esac
