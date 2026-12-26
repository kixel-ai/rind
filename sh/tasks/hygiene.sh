#!/usr/bin/env bash
# Implementation for dispatch task hygiene.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:hygiene)
            run python3 admin/audit hygiene
            # A run over every task has no base.
            if [[ -n "$merge_base" ]]; then run python3 admin/check-upstream-license attribution "$merge_base"; fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
