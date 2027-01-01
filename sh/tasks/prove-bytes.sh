#!/usr/bin/env bash
# Implementation for dispatch task prove-bytes.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:prove-bytes)
            link_target
            if [[ "${GITHUB_ACTIONS:-}" == true ]]; then
                # Take statements only from the archives the workflow restored
                # from main's cache, never from what an earlier candidate left
                # in the runner's home, and print any that they lack.
                run sh/subshell.sh hol-light -- env \
                    XDG_CACHE_HOME="$PWD/.tmp/bytes-cache" XDG_CONFIG_HOME="$PWD/.tmp/bytes-config" \
                    admin/prove bytes
            else
                run sh/subshell.sh hol-light -- admin/prove bytes --cached
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
