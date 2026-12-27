#!/usr/bin/env bash
# Implementation for dispatch task ct-sde.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:ct-sde)
            run python3 admin/ct-sde-test
            run python3 admin/ct-qemu-test
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
