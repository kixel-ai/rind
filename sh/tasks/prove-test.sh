#!/usr/bin/env bash
# Implementation for dispatch task prove-test.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:prove-test)
            run bash sh/test-prove.sh
            run python3 admin/prove-lib-test
            run bash admin/check-quote-test
            run python3 admin/translation-cache-test
            run python3 admin/vg-bytes --self-test
            run python3 admin/kraken-objects-test
            run python3 admin/lean-copies-test
            run python3 admin/lean-modules-test
            run python3 admin/lean-verdicts-test
            run python3 admin/vg-bridges-test
            run python3 admin/memory-budget-test
            run python3 admin/prove-fork-dependents-test FixtureTests
            run python3 admin/upstream-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
