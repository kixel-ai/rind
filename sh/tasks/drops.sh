#!/usr/bin/env bash
# Implementation for dispatch task drops.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:drops)
            run python3 admin/drop-manifest
            run python3 admin/drop-glue-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
