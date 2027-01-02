#!/usr/bin/env bash
# Run `just ci`: quest.toml's tasks over the branch diff against BASE (the PR
# base, then a main upstream, then origin/main), or every task with --all.
# Over a diff it runs the pr tier, the merge queue's set, plus the nightly
# tasks a PR owes before it opens: rs-extended, semver, site if the diff edits
# it, edits the prose that deploys it, or deletes a file, and rs-extended-full
# if it edits the fuzz targets or the benches. Quest reuses this host's passes
# for the same inputs.
# CHECK_QUEUE=1, for the merge queue, runs the pr tier's affected tasks alone,
# stops at the first failure, and reuses no pass an earlier run left on disk.
# CHECK_MODULES names the tasks to run instead, whatever their tier, or in the
# queue the affected tasks to keep. One with a leading `-` is a task to leave
# out instead.
# --all runs every task over the whole tree and
# reuses no pass.
# --query prints the tasks it would run without running them.
set -euo pipefail

usage="usage: sh/ci.sh [BASE|--all] [--query]"
base=${1:-}
query=${2:-}
if [[ $# -gt 2 || (-n "$query" && "$query" != --query) ]]; then
    echo "$usage" >&2
    exit 2
fi

if [[ -z "$query" && -z "${CHECK_QUEUE:-}" && "${GITHUB_ACTIONS:-}" != true &&
    -z "${QUEST_GATE_ADMITTED:-}${QUEST_GATE_LEASE:-}" && "${RIND_NO_GATE:-}" != 1 ]] &&
    command -v quest >/dev/null 2>&1; then
    exec quest gate -- env QUEST_GATE_ADMITTED=1 "$0" "$@"
fi

cd "$(git rev-parse --show-toplevel)"

tier=nightly
[[ -z "${CHECK_QUEUE:-}" ]] || tier='pr'
args=(--tier "$tier")
if [[ "$base" == --all ]]; then
    args+=(--all --no-cache)
else
    # Resolved once, so a second PR lookup cannot pick another base for
    # semver's check than for the selection.
    merge_base=$(quest changed --merge-base "$base")
    args+=(--base "$merge_base")
fi
fresh=
if [[ -n "${CHECK_QUEUE:-}" ]]; then
    args+=(--fail-fast)
    # Quest uploads no pass under --no-local-cache, so the queue's own runner
    # drops the passes on its disk below instead. It keeps the dev shells
    # Quest captured, which are keyed on their derivation and hold no pass.
    if [[ "${GITHUB_ACTIONS:-}" == true ]]; then fresh=1; else args+=(--no-local-cache); fi
fi

named=()
skip=()
for word in ${CHECK_MODULES:-}; do
    if [[ "$word" != -* ]]; then
        named+=("$word")
    elif grep -qxF "[tests.${word#-}]" quest.toml; then
        skip+=("${word#-}")
    else
        echo "error: CHECK_MODULES skips '${word#-}', which is no quest.toml task" >&2
        exit 2
    fi
done

only=()
if ((${#named[@]})) && [[ -z "${CHECK_QUEUE:-}" || "$base" == --all ]]; then
    only=("${named[@]}")
elif [[ "$base" != --all ]]; then
    # Not piped, so a failed query fails the run instead of reading as no
    # affected task.
    picked=$(quest test "${args[@]}" --json)
    owed='["rs-extended", "semver"]'
    [[ -z "${CHECK_QUEUE:-}" ]] || owed='[]'
    names=$(jq -r --argjson owed "$owed" '.include[] | select(.tier == "pr" or (.task as $t | $owed | index($t))) | .task' <<<"$picked")
    while IFS= read -r name; do
        [[ -z "$name" ]] || only+=("$name")
    done <<<"$names"
    # What a task's paths cannot say: admin/test-scope's map changes when a
    # file under rind/src/{low,mid,high}/ is added or deleted, a rename's two
    # sides included.
    layout=$({
        git diff --name-only --no-renames --diff-filter=AD "$merge_base"
        git ls-files --others --exclude-standard
    } | grep -E '^rind/src/(low|mid|high)/' || true)
    if [[ -n "$layout" && " ${only[*]+"${only[*]}"} " != *" scope "* ]]; then
        only+=(scope)
    fi
    # The nightly run builds the site, the fuzz targets and the benches
    # whatever reaches them. A PR owes them for a change to their own code. It
    # also owes the site for the prose whose merge deploys it at once
    # (.github/workflows/site-deploy.yml), and for a deleted file, whose link
    # the site's check catches, and which site/inputs.txt need not list.
    if [[ -z "${CHECK_QUEUE:-}" ]]; then
        edited=$({
            git diff --name-only --no-renames "$merge_base"
            git ls-files --others --exclude-standard
        })
        deleted=$(git diff --name-only --no-renames --diff-filter=D "$merge_base")
        site='^(site/|(sh/site\.sh|README\.md|docs/(cookbook|migrating/guide|platforms|randomness)\.md)$)'
        if [[ -n "$deleted" ]] || grep -qE "$site" <<<"$edited"; then only+=(site); fi
        if grep -qE '^(fuzz|rind-bench[^/]*)/' <<<"$edited"; then only+=(rs-extended-full); fi
    fi
    # The queue's CHECK_MODULES keeps only the affected tasks it names, as
    # the aarch64 job's does those whose result depends on the host.
    if ((${#named[@]})); then
        kept=()
        if ((${#only[@]})); then
            for name in "${only[@]}"; do
                [[ " ${named[*]} " != *" $name "* ]] || kept+=("$name")
            done
        fi
        if ((${#kept[@]})); then only=("${kept[@]}"); else only=(); fi
    fi
fi
kept=()
if ((${#only[@]})); then
    for name in "${only[@]}"; do
        skipped=
        if ((${#skip[@]})); then
            for skip_name in "${skip[@]}"; do
                if [[ "$skip_name" == "$name" ]]; then
                    skipped=1
                    break
                fi
            done
        fi
        [[ -n "$skipped" ]] || kept+=("$name")
    done
fi
if ((${#kept[@]})); then only=("${kept[@]}"); else only=(); fi
if ((${#only[@]})); then
    for name in "${only[@]}"; do args+=(--only "$name"); done
elif [[ "$base" == --all ]] && ((${#named[@]} == 0)); then
    if ((${#skip[@]})); then
        for name in "${skip[@]}"; do args+=(--skip "$name"); done
    fi
else
    # Without --only, Quest would run its default tasks.
    echo "ci: no task to run" >&2
    exit 0
fi

if [[ -n "$query" ]]; then
    quest test "${args[@]}" --json | jq -r '.include[] | select(.tier != null) | .task'
    exit
fi
if [[ -n "$fresh" ]]; then
    cache=${XDG_CACHE_HOME:-$HOME/.cache}/quest
    rm -rf "$cache/tasks"
fi
exec quest test "${args[@]}"
