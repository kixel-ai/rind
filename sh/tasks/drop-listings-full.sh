#!/usr/bin/env bash
# Implementation for dispatch task drop-listings-full.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:drop-listings | check:drop-listings-full)
            link_target
            run sh/subshell.sh ct-vartime -- admin/prove drop-listings --check
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
