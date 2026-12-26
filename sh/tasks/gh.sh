#!/usr/bin/env bash
# Implementation for dispatch task gh.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:gh)
            run actionlint
            # See queue-build.yml: main's copy runs against every group's tree.
            if grep -nE '^[[:space:]]*(-[[:space:]]*)?uses:[[:space:]]*\./' .github/workflows/queue-build.yml; then
                echo "error: queue-build.yml must use no local action; put the setup in \`just ci\`" >&2
                return 1
            fi
            run sh/alert.sh check
            run sh/pins.sh
            run sh/release-check.sh --check >/dev/null
            run sh/select-jobs.sh --check
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
