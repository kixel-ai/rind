#!/usr/bin/env bash
# Implementation for dispatch task abi-check-extended.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:abi-check-extended)
            clippy_wrapper
            link_target
            CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target}/abi-check run sh/abi-check.sh
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
