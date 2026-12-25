#!/usr/bin/env bash
# Runs `admin/prove` with these arguments in its dev shell, under a `quest gate`
# deadline that outlasts the longest wait for a Lean slot and the time budget
# the run starts once it has one (`hold_lean_host`).
#
# Before a Lean run takes its place in the host's queue, this runs the offline
# checks no Lean build can repair, about three seconds of them:
# admin/lean-modules, admin/proof-quotes, and unless the run names its modules,
# admin/check-hand-model-quotes. `admin/ledger check` is not one, since
# `lean --changed` is what refreshes it. RIND_PROVE_NO_PREFLIGHT=1 skips them;
# `admin/prove` makes the first two again, in its own shell.
set -euo pipefail
if [[ -n ${QUEST_GATE_ADMITTED:-} ]]; then
    echo "just prove: run this outside \`quest gate\`: it starts its own, and an outer one's deadline would also count the wait for a Lean slot" >&2
    exit 2
fi

# Whether these arguments run Lean: `whole`, `named` for the modules they name,
# or nothing.
lean_run() {
    while [[ ${1:-} == --* ]]; do
        if [[ $1 == --verdict-dir && $# -gt 1 ]]; then shift; fi
        shift
    done
    case ${1:-} in
    '') echo whole ;;
    lean)
        shift
        case ${1:-} in
        '' | --changed | --changed=* | --reuse-key) echo whole ;;
        *) echo named ;;
        esac
        ;;
    esac
}

# The host's own python3 and bash run these. An old one, as on macOS, or none
# leaves them to `admin/prove`.
preflight() (
    cd "$(dirname "${BASH_SOURCE[0]}")/.."
    python3 -c 'import sys; sys.exit(sys.version_info < (3, 11))' 2>/dev/null || return 0
    python3 admin/lean-modules || return
    python3 admin/proof-quotes check || return
    if [[ $1 == whole ]] && ((BASH_VERSINFO[0] >= 5)) && realpath -m . >/dev/null 2>&1; then
        dir=$(mktemp -d)
        trap 'rm -rf "$dir"' EXIT
        bash admin/check-hand-model-quotes "$dir" || return
    fi
)
run=$(lean_run "$@")
if [[ -n $run && ${RIND_PROVE_NO_PREFLIGHT:-} != 1 ]] && ! preflight "$run"; then
    echo "just prove: stopped before waiting for a Lean slot, since the check above fails whatever Lean builds" >&2
    exit 1
fi
exec quest gate --timeout 12h sh/subshell.sh prove -- admin/prove "$@"
