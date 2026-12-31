#!/usr/bin/env bash
# Pick the jobs, and the matrix rows, that a dispatched workflow run named in
# its `jobs` input, for the workflow's `select` job to hand the rest.
#
# Usage: sh/select-jobs.sh WORKFLOW 'ENTRY...'
#        sh/select-jobs.sh --check
#
# Each ENTRY is a job ID, which runs the job whole, or `job:value,...`, which
# runs only the rows of its matrix that take each named value on that value's
# axis, as `portable:32` runs portable's one 32-bit row. A job whose `exclude`
# falls back to rows of its own skips those when named whole, as the schedule
# does, and runs them only when its entry names their values. Entries are
# separated by single spaces, which the concurrency group reads them by, and
# come in any order, as do a job's values. Naming one twice, or anything else,
# such as a typo, fails, so a dispatch never quietly runs nothing.
#
# It prints, for $GITHUB_OUTPUT, `jobs=`, a JSON array of the named job IDs,
# and `exclude=`, a JSON object of each filtered job's matrix exclusions. A
# job checks the first in its `if:` and takes the second as its matrix's
# `exclude`; only a matrix of literal axes, without `include`, takes a filter,
# since GitHub adds back an excluded row that an `include` names.
#
# `--check`, which `just ci` runs, fails a job of a workflow taking a `jobs`
# input that would run whatever the selection says, or after `select` failed,
# or that lacks the `!cancelled()` that keeps GitHub from skipping it whenever
# `select` skips, and a workflow whose concurrency group keys on `inputs.jobs`
# without naming each job, which keeps one set of whole jobs to one group
# however its entries are ordered (a group cannot sort). It also fails a
# workflow taking `jobs`, `benches` or `targets` whose `select` or `guard` job
# does not refuse a dispatch off main that names none and does not pass `all`,
# or whose concurrency group lets a refused run cancel another.
# sh/test_dispatch_guard.py checks which jobs then run.
set -euo pipefail

usage="usage: sh/select-jobs.sh WORKFLOW 'ENTRY...' | --check"
cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [[ "${1:-}" == --check ]]; then
    [[ $# -eq 1 ]] || {
        echo "$usage" >&2
        exit 2
    }
    errors=0
    for file in .github/workflows/*.yml; do
        # shellcheck disable=SC2016 # A jq program, not a shell expansion.
        problems=$(yq -o=json . "$file" | jq -r '
            (.on | if type == "object" then .workflow_dispatch.inputs // {} else {} end) as $inputs
            | ("jobs", "benches", "targets" | select(. as $i | $inputs | has($i))) as $filter
            | .on.workflow_call.inputs as $call
            | (if $call.mode.required then "mode" else "called" end) as $caller
            | "!inputs.\($caller) && github.ref != '\''refs/heads/main'\''" as $direct
            | "\($direct) && !inputs.\($filter) && !inputs.all" as $bare
            | (if $filter == "jobs" then $bare else "\($direct) && !inputs.all" end) as $guard
            | "${{ \($bare) && format('\''-{0}'\'', github.run_id) || '\'''\'' }}" as $suffix
            | (if $inputs.all | .type == "boolean" and .default == false | not then
                    "takes \($filter) but no boolean input all, false by default"
                else empty end),
                (if ($inputs | has($caller)) or ($caller == "called" and
                     ($call.called.type != "boolean" or $call.called.default != true)) then
                    "needs a workflow_call-only input \($caller)"
                else empty end),
                (if [.jobs | .select // .guard // {} | .steps // [] | .[]
                        | select(.if == "${{ \($guard) }}" and (.run // "" | contains("exit 1"))
                            and ($filter == "jobs" or (.env.FILTER == "${{ inputs.\($filter) }}" and
                                (.run | startswith("[[ $FILTER =~ ^[[:blank:]]*[^[:space:]] ]] && exit 0\n")))))] == [] then
                    "no step of a select or guard job fails if: ${{ \($guard) }} and no \($filter) named"
                else empty end),
                (if .concurrency and (.concurrency.group // "" |
                    endswith($suffix) and (rtrimstr($suffix) | contains("inputs.\($filter)")) | not) then
                    "a run it refuses can cancel another: end the concurrency group with \($suffix)"
                else empty end),
            if $filter != "jobs" then empty
            elif .jobs | has("select") | not then "has no select job"
            else
                (.concurrency.group // "" | tostring) as $group
                | ((if $group | contains("inputs.jobs") then
                        .jobs | keys_unsorted[] | select(. != "select") | . as $id
                            | select($group | contains("'\'' \($id) '\''") | not)
                            | "the concurrency group does not test inputs.jobs for \($id) as '\'' \($id) '\''"
                    else empty end),
                    (.jobs | to_entries[] | select(.key != "select")
                        | .key as $id | .value
                        | if ([.needs // []] | flatten | index("select")) == null then "\($id) does not need select"
                          elif (.if // "" | tostring | contains("needs.select.outputs.jobs") and contains("'\''\($id)'\''") | not)
                          then "\($id) does not check needs.select.outputs.jobs for itself in its if:"
                          elif (.if | tostring | contains("needs.select.result == '\''skipped'\''") and (contains("inputs.jobs") | not) | not)
                          then "\($id) can run after select fails: its if: needs needs.select.result == '\''skipped'\'' in place of !inputs.jobs"
                          elif (.if | tostring | test("!\\s*cancelled\\(\\)") | not)
                          then "\($id) skips whenever select does: its if: needs !cancelled()"
                          else empty end))
            end')
        while IFS= read -r problem; do
            [[ -z "$problem" ]] || {
                echo "error: $file: $problem" >&2
                errors=1
            }
        done <<<"$problems"
    done
    exit "$errors"
fi
[[ $# -eq 2 ]] || {
    echo "$usage" >&2
    exit 2
}

# Lean's full replay is intentionally unavailable as a targeted branch
# dispatch. The workflow passes these values explicitly because GitHub does
# not expose workflow inputs to a shell step as environment variables. Keep
# the check here as well as in the workflow guard so a direct script call
# cannot accidentally start the unbounded path.
dispatch_mode=${WORKFLOW_MODE:-${INPUTS_MODE:-}}
dispatch_all=${WORKFLOW_ALL:-${INPUTS_ALL:-false}}
if [[ -n ${GITHUB_REF:-} && $GITHUB_REF != refs/heads/main && -z $dispatch_mode && $dispatch_all != true && $2 =~ (^|[[:space:]])lean([[:space:]]|$) ]]; then
    echo "sh/select-jobs.sh: cannot dispatch Lean jobs off main; run 'just prove lean --changed' locally or pass -f all=true" >&2
    exit 1
fi

# shellcheck disable=SC2016 # A jq program, not a shell expansion.
yq -o=json . "$1" | jq -r --arg entries "$2" '
    def fail($msg): "sh/select-jobs.sh: \($msg)\n" | halt_error(1);
    (.jobs | keys_unsorted - ["select"]) as $ids
    | .jobs as $jobs
    | ($entries | [splits("\\s+") | select(. != "")]) as $split
    | if $split == [] then fail("names no job")
      elif $split | join(" ") != $entries then fail("separate entries with single spaces, as the concurrency group reads them")
      else . end
    | $split as $entries
    | [$entries[] | capture("^(?<id>[^:]+)(:(?<values>.+))?$") // fail("cannot read \(.)")
        | .values |= (if . == null then [] else split(",") end)
        | . as {$id}
        | .index = ($ids | index($id) // fail("no job \($id); jobs: \($ids | join(" "))"))] as $picks
    | if ([$picks[].index] | length) != ([$picks[].index] | unique | length) then
        fail("name each job once")
      else . end
    | ($picks | sort_by(.index)) as $picks
    | {
        jobs: [$picks[].id],
        exclude: [$picks[] | select(.values != []) | .id as $id | .values as $values
            | $jobs[$id].strategy.matrix as $matrix
            | if ($matrix.exclude // "" | tostring | contains("needs.select.outputs.exclude") | not)
                or ($matrix | has("include")) then
                fail("\($id) takes no row filter: its matrix needs literal axes, no include, and the select job'\''s exclude")
              else . end
            # Every value of every literal axis, in matrix order.
            | [$matrix | to_entries[] | select(.key != "exclude" and (.value | type) == "array")
                | .key as $axis | .value[] | {axis: $axis, value: ., name: tostring}] as $all
            | [$values[] as $name | [$all | to_entries[] | select(.value.name == $name)]
                | if length == 1 then .[0] | {index: .key} + .value
                  elif length == 0 then fail("\($id) has no row value \($name); values: \([$all[].name] | join(" "))")
                  else fail("\($id): \($name) names more than one axis") end] as $named
            | if ([$named[].index] | length) != ([$named[].index] | unique | length) then
                fail("name each of \($id)'\''s values once")
              else . end
            | ($named | sort_by(.index)) as $named
            | ([$named[].axis] | unique) as $axes
            | if [$axes[] as $a | [$all[] | select(.axis == $a)] - [$named[] | del(.index)]] | any(. == []) then
                fail("\($id): naming every value of an axis is naming none")
              else . end
            | {key: $id, value: [$all[] | select(.axis as $a | $axes | index($a))
                | select(.name as $n | [$named[].name] | index($n) | not) | {(.axis): .value}]}
        ] | from_entries
      }
    | "jobs=\(.jobs | tojson)", "exclude=\(.exclude | tojson)"'
