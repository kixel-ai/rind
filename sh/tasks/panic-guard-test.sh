#!/usr/bin/env bash
# Implementation for dispatch task panic-guard-test.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:panic-guard-test)
            run python3 admin/panic-guard-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
