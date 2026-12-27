#!/usr/bin/env bash
# Implementation for dispatch task compat.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:compat)
            run python3 admin/x86-cpu markdown-table >"$logs/compat.md"
            run diff -u docs/compatibility.md "$logs/compat.md"
            ;;
        fix:compat)
            run python3 admin/x86-cpu markdown-table >docs/compatibility.md
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
