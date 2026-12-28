#!/usr/bin/env bash
# Implementation for dispatch task drop-listings-test.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:drop-listings-test)
            run sh/subshell.sh ct-vartime -- admin/prove drop-listings --self-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
