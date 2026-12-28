#!/usr/bin/env bash
# Implementation for dispatch task windows-redzone.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:windows-redzone)
            run python3 admin/check-windows-redzone
            run python3 admin/check-windows-redzone-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
