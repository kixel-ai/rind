#!/usr/bin/env bash
# Implementation for dispatch task fixtures.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:fixtures)
            link_target
            run cargo check --manifest-path admin/build-cost-fixtures/rind/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-target}"
            run cargo check --manifest-path admin/build-cost-fixtures/rustls/Cargo.toml --features rind --target-dir "${CARGO_TARGET_DIR:-target}"
            run admin/linked-aead
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
