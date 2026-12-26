#!/usr/bin/env bash
# Implementation for dispatch task format.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:format)
            rustfmt_changed --check
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
