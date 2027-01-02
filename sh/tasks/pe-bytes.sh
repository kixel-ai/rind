#!/usr/bin/env bash
# Implementation for dispatch task pe-bytes.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:pe-bytes)
            link_target
            run sh/subshell.sh ct-vartime -- bash -euo pipefail -c 'admin/pe-bytes-test; admin/pe-bytes'
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
