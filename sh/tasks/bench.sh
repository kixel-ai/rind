#!/usr/bin/env bash
# Implementation for dispatch task bench.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:bench)
            run python3 admin/proof-docs-test
            run python3 admin/red-team-test
            run python3 admin/bench-live-test
            if [[ "$action" == task && -n "$merge_base" ]]; then
                quest changed "$merge_base" >"$changed"
            fi
            if grep -qE '^(admin/bench-report$|benchmarks/(constant-time\.toml|data/|gaps\.toml|tiers-intro\.md$)|docs/benchmarks\.md$)' "$changed"; then
                run python3 admin/bench-report render --check
            else
                run python3 admin/bench-report check
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
