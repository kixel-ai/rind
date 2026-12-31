#!/usr/bin/env bash
# Implementation for dispatch task ledger.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:ledger)
            run python3 admin/lean-copies
            run python3 admin/lean-modules
            run python3 admin/vg-bridges --imports
            run python3 admin/ledger check
            run python3 admin/ledger-test --live
            if [[ -n "$all" ]] || grep -qE '^(rind/src/|proofs/.*\.lean$|admin/check-quote\.sh$|admin/proof-quotes(|-hand-models)$)' "$changed"; then
                run python3 admin/proof-quotes hand-models
            fi
            # Also holds the committed bindings to the Rust calls they describe.
            run python3 admin/prove-bytes-test
            # Its routine walk asserts each kernel's source lines, which
            # otherwise only proof-quotes-test and prove.yml reach.
            run python3 admin/prove-bytes list >/dev/null
            ;;
        fix:ledger)
            run python3 admin/lean-copies --fix
            run python3 admin/ledger fix
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
