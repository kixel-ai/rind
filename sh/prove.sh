#!/usr/bin/env bash
# Runs `admin/prove` with these arguments in its dev shell, under a `quest gate`
# deadline that outlasts the longest wait for a Lean slot and the time budget
# the run starts once it has one (`hold_lean_host`).
set -euo pipefail
# Quest 0.39 names the gate a command runs in QUEST_GATE_LEASE, and rind's scripts
# set QUEST_GATE_ADMITTED=1 in theirs. sh/test-guards.sh checks that each script
# reads the two alike.
if [[ ${QUEST_GATE_ADMITTED:-} == 1 || -n ${QUEST_GATE_LEASE:-} ]]; then
    echo "just prove: run this outside \`quest gate\`: it starts its own, and an outer one's deadline would also count the wait for a Lean slot" >&2
    exit 2
fi
# The admin/prove subcommand after its global options, or nothing for a full run.
subcommand() {
    case ${1:-} in
        --no-verdict-cache|--verdict-dir=?*) shift ;;
        --verdict-dir) [[ -z ${2:-} ]] || shift 2 ;;
    esac
    if [[ ${1:-} == --fast ]]; then shift; fi
    printf '%s\n' "${1:-}"
}
mode=$(subcommand "$@")
preflight() (
    [[ $mode == lean || -z $mode ]] || return 0

    # Only check sources here. A Lean run can repair a stale proof ledger.
    python3 admin/lean-copies
    python3 admin/lean-modules
    out=$(mktemp -d "${TMPDIR:-/tmp}/rind-quotes.XXXXXXXX")
    trap 'rm -rf "$out"' EXIT
    admin/proof-quotes hand-models
    admin/proof-quotes check
)
if [[ ${RIND_PROVE_NO_PREFLIGHT:-} != 1 ]]; then
    preflight
fi
# Only the `vg` shell has the tools `admin/prove vg` needs, such as llvm-mc.
shell=prove
if [[ $mode == vg ]]; then shell=vg; fi
# The run keeps its gate slot while it waits for a Lean slot. It has to: admission
# charges the memory cap of the scope the run is in, which is the one this gate
# creates and `cap_gate_scope` lowers.
exec quest gate --timeout 12h sh/subshell.sh "$shell" -- admin/prove "$@"
