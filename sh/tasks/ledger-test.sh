#!/usr/bin/env bash
# Implementation for dispatch task ledger-test.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:ledger-test)
            run python3 admin/ledger-test
            run python3 admin/proof-quotes-test
            run python3 admin/lean-translations-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
