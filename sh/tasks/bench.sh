#!/usr/bin/env bash
# Implementation for dispatch task bench.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:bench)
            run python3 admin/proof-docs-test
            run python3 admin/bench-live-test
            run python3 admin/bench-report render --check
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
