#!/usr/bin/env bash
# Implementation for dispatch task semver.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:semver)
            run bash sh/test-semver.sh
            # Reuse sh/ci.sh's diff base, Quest's QUEST_BASE, so a second PR
            # lookup cannot fall back to main and let a parent's `!` waive a
            # child's break. A run over every task has none.
            if [[ -z "$merge_base" ]]; then
                run sh/semver.sh
            else
                run sh/semver.sh "$merge_base"
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
