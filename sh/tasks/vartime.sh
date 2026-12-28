#!/usr/bin/env bash
# Implementation for dispatch task vartime.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:vartime)
            run sh/subshell.sh ct-vartime -- admin/ct-vartime-test
            # No target scans every one.
            run sh/subshell.sh ct-vartime -- admin/ct-vartime
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
