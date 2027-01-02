#!/usr/bin/env bash
# Run `just check` or `just fix` over one resolved branch diff, or one
# quest.toml task over the whole tree.
# check, the local loop before a push, runs only the Rust tests and the
# repository lints that take a second, narrowing rind's tests to the
# primitives the diff touches (admin/test-scope). `just ci` and the merge queue
# run quest.toml's tasks instead (sh/ci.sh), each of which calls
# `sh/dispatch.sh task NAME`: that runs NAME's step over the whole tree, as
# Quest's cache keys a pass on the task's inputs rather than on a diff, and
# takes a Cargo task's crates from QUEST_CARGO_PACKAGES.
# check and fix run CHECK_JOBS lanes of modules at once (default 3); 1 runs
# them in order and streams their output. CHECK_MODULES limits the selection
# to the modules it names, or skips those named with a leading `-`.
set -euo pipefail

usage="usage: sh/dispatch.sh check|fix [BASE|--all] | task NAME"
action=${1:?$usage}
base=${2:-}
if (($# > 2)); then
    echo "$usage" >&2
    exit 2
fi
case "$action" in
    check | fix) ;;
    task) [[ -n "$base" ]] || {
        echo "$usage" >&2
        exit 2
    } ;;
    *)
        echo "$usage" >&2
        exit 2
        ;;
esac

# A host toolchain may differ from CI's pinned one. This flake's dev shell sets
# IN_RIND_DEV_SHELL. Checked before the gate, so a mistake costs no wait for a slot.
if [[ -z "${IN_RIND_DEV_SHELL:-}" && -z "${ALLOW_HOST_TOOLCHAIN:-}" ]]; then
    echo "error: run inside the Nix dev shell ('nix develop' or direnv) so tools match CI" >&2
    echo "       or set ALLOW_HOST_TOOLCHAIN=1 to use the host toolchain anyway" >&2
    exit 1
fi

if [[ "$action" != task && "${GITHUB_ACTIONS:-}" != true &&
    "${QUEST_GATE_ADMITTED:-}" != 1 && -z "${QUEST_GATE_LEASE:-}" && "${RIND_NO_GATE:-}" != 1 ]] &&
    command -v quest >/dev/null 2>&1; then
    exec quest gate -- env QUEST_GATE_ADMITTED=1 "$0" "$@"
fi

cd "$(git rev-parse --show-toplevel)"
# Keep doctest runner selection shared with its focused shell tests.
source sh/doctest-env.sh
# The modules' Python reads and writes UTF-8, as rind's files are, rather than
# the locale's encoding, which on Windows is a code page such as cp1252.
export PYTHONUTF8=1
# shellcheck disable=SC1091 # shared task helpers are sourced by the dispatcher
source sh/tasks/lib.sh
