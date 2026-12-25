#!/usr/bin/env bash
# Prints, as step outputs, what queue-build.yml must set up for the candidate's
# diff against BASE, under the job's own CHECK_QUEUE and CHECK_MODULES:
#
#   has_tasks=false  `just ci` would run nothing, so skip it
#   needs_mbx=false  no task compiles through Cargo, so skip mbx's setup
#
# Usage: sh/queue-setup.sh BASE
#
# A task not listed here needs mbx, so a new one compiles through it until
# someone shows it need not. A failed query fails this script, and the
# workflow then sets up everything, so `just ci` reports the failure.
set -euo pipefail

# These run scripts, linters, or `cargo metadata`, `deny`, and `vet`, which
# compile nothing. `ledger` builds a tool of its own, and `shell` tests mbx.
light=" audit bench bench-test compat ct-sde deny format gh ledger-test license nix prove-test quest testing versions vet "

cd "$(dirname "${BASH_SOURCE[0]}")/.."
tasks=$(sh/ci.sh "${1:?usage: sh/queue-setup.sh BASE}" --query)
has_tasks=false needs_mbx=false
while IFS= read -r task; do
    [[ -n "$task" ]] || continue
    has_tasks=true
    [[ "$light" == *" $task "* ]] || needs_mbx=true
done <<<"$tasks"
echo "queue-setup: ${tasks:-no task}" | paste -sd ' ' >&2
echo "has_tasks=$has_tasks"
echo "needs_mbx=$needs_mbx"
