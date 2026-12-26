#!/usr/bin/env bash
# Implementation for dispatch task structure-source.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:structure-source)
            run admin/structure source
            run python3 admin/test-scope check-files
            run python3 admin/aeneas-lint-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
