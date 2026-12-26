#!/usr/bin/env bash
# Implementation for dispatch task vg-traces.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:vg-traces)
            run python3 admin/check-vg-traces
            run python3 admin/ct-binsec --check
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
