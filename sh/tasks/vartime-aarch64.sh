#!/usr/bin/env bash
# Implementation for dispatch task vartime-aarch64.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:vartime-aarch64)
            link_target
            run sh/subshell.sh ct-vartime -- admin/ct-vartime aarch64
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
