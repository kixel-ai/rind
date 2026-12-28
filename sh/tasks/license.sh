#!/usr/bin/env bash
# Implementation for dispatch task license.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:license)
            run bash admin/scan-license
            run python3 admin/check-upstream-license
            run python3 admin/check-upstream-license-test
            ;;
        fix:license)
            run bash admin/scan-license fix
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
