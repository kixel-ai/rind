#!/usr/bin/env bash
# Implementation for dispatch task bench-static.
# shellcheck disable=SC2154
task() {
    case "$1:$2" in
        check:bench-static) run python3 admin/bench-live-test --static ;;
        *) echo "error: $1 has no step for $2" >&2; return 2 ;;
    esac
}
