#!/usr/bin/env bash
# Implementation for dispatch task patch.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:patch)
            run sh/patch.sh
            ;;
        fix:patch)
            run cargo fmt --manifest-path patch/fixture/Cargo.toml
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
