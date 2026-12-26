#!/usr/bin/env bash
# Implementation for dispatch task ledger.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:ledger)
            # The full walk below validates every tracked proof. The changed
            # invocation also compares heartbeat ceilings with the merge base,
            # including the shrink-only allowlist rule used by pull requests.
            if [[ -n "$merge_base" ]]; then
                run python3 admin/lean-modules --changed "$merge_base"
            fi
            run python3 admin/lean-modules
            run python3 admin/vg-bridges --imports
            run python3 admin/ledger check
            if [[ -n "$all" ]] || grep -qE '^(rind/src/|proofs/.*\.lean$|admin/check-hand-model-quotes$|admin/check-quote\.sh$|admin/proof-quotes$)' "$changed"; then
                run bash admin/check-hand-model-quotes
            fi
            # Also holds the committed bindings to the Rust calls they describe.
            run python3 admin/prove-bytes-test
            # Its routine walk asserts each kernel's source lines, which
            # otherwise only proof-quotes-test and prove.yml reach.
            run python3 admin/prove-bytes list >/dev/null
            ;;
        fix:ledger)
            run python3 admin/ledger fix
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
