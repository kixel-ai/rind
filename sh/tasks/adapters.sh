#!/usr/bin/env bash
# Implementation for dispatch task adapters.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:adapters)
            link_target
            run python3 admin/adapter-api
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
