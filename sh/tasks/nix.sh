#!/usr/bin/env bash
# Implementation for dispatch task nix.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:nix)
            files '*.nix'
            run xargs -0 nixfmt --check <"$listed"
            ;;
        fix:nix)
            files '*.nix'
            run xargs -0 nixfmt <"$listed"
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
