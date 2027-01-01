#!/usr/bin/env bash
# Implementation for the dispatch task panic-guard.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:panic-guard)
            run python3 admin/panic-guard check
            ;;
        fix:panic-guard)
            run python3 admin/panic-guard fix
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
