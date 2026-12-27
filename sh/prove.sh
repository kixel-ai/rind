#!/usr/bin/env bash
# Runs `admin/prove` with these arguments in its dev shell, under a `quest gate`
# deadline that outlasts the longest wait for a Lean slot and the time budget
# the run starts once it has one (`hold_lean_host`).
set -euo pipefail
if [[ -n ${QUEST_GATE_ADMITTED:-} ]]; then
    echo "just prove: run this outside \`quest gate\`: it starts its own, and an outer one's deadline would also count the wait for a Lean slot" >&2
    exit 2
fi
# Skip admin/prove's global options locally, preserving its original argv.
preflight() (
    case ${1:-} in
        --no-verdict-cache|--verdict-dir=?*) shift ;;
        --verdict-dir) [[ -n ${2:-} ]] || return 0; shift 2 ;;
    esac
    if [[ ${1:-} == --fast ]]; then shift; fi
    [[ ${1:-} == lean || -z ${1:-} ]] || return 0

    # Only check sources here. A Lean run can repair a stale proof ledger.
    python3 admin/lean-modules
    out=$(mktemp -d "${TMPDIR:-/tmp}/rind-quotes.XXXXXXXX")
    trap 'rm -rf "$out"' EXIT
    admin/check-hand-model-quotes "$out"
    admin/proof-quotes check
)
if [[ ${RIND_PROVE_NO_PREFLIGHT:-} != 1 ]]; then
    preflight "$@"
fi
exec quest gate --timeout 12h sh/subshell.sh prove -- admin/prove "$@"
