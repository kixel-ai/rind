#!/usr/bin/env bash
# Implementation for dispatch task scope.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:scope)
            # Under the wrapper and warnings `rs` builds rind's tests with,
            # so the two share one build.
            local filter out
            clippy_wrapper
            packages=(-p rind -p rind-tests)
            if [[ " ${selected[*]} " == *" rs "* ]]; then
                out=$(rs_select) || return 1
                mapfile -t packages < <(printf '%s' "$out")
                filter=$(rs_scope "${packages[@]}") || return 1
                # A scoped rs run selects rind and rind-tests. A run that selects
                # other crates cannot share rind's test build.
                if [[ -n "$filter" ]] || ! names rind "${packages[@]}"; then
                    packages=(-p rind -p rind-tests)
                fi
            fi
            run python3 admin/test-scope check "${packages[@]}"
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
