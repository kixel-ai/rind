#!/usr/bin/env bash
# Implementation for dispatch task audit.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:audit)
            run python3 admin/audit check
            run python3 admin/audit-test
            ;;
        fix:audit)
            run python3 admin/audit fix
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
