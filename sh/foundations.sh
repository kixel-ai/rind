#!/usr/bin/env bash
# Writes what the maintainer has left to sign under today's ✓s, in the order to
# sign it, to .tmp/foundations.md. The first run, and one after a proof changed,
# builds the modules that prove those ✓s, waiting for a Lean slot, and replays
# none of them: the run that keeps a ✓ does.
set -euo pipefail
cd "$(dirname "$0")/.."
modules=$(python3 admin/foundation_sources.py modules)
if [[ -n $modules ]]; then
    mapfile -t modules <<<"$modules"
    # Before the build, so that one an edit overtakes is not kept as current.
    state=$(python3 admin/foundation_sources.py state)
    sh/prove.sh lean "${modules[@]}"
    # It can rebuild a module Lake's cache restored empty.
    RIND_IN_PROVE=1 quest gate sh/subshell.sh prove -- python3 admin/foundation_sources.py graphs "$state"
fi
exec quest gate python3 admin/foundation_sources.py list
