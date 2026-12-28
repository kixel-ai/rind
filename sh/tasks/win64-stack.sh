#!/usr/bin/env bash
# Implementation for dispatch task win64-stack.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:win64-stack)
            run sh/subshell.sh ct-vartime -- admin/win64-stack-test
            run sh/subshell.sh ct-vartime -- admin/win64-stack
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
