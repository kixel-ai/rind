#!/usr/bin/env bash
# Implementation for dispatch task abi-check.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:abi-check)
            clippy_wrapper
            link_target
            # Its cfg shares no build of rind with `rs`, so a directory of its
            # own lets the two compile at once rather than wait for one lock.
            CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target}/abi-check run sh/abi-check.sh --lib
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
