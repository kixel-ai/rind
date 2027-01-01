#!/usr/bin/env bash
# Implementation for dispatch task shell.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:shell)
            files 'sh/*.sh'
            run xargs -0 shellcheck <"$listed"
            run bash sh/test-dispatch.sh
            run bash sh/test-doctest.sh
            run nix develop .#prove --command bash sh/test-guards.sh
            run bash sh/test-subshell.sh
            run bash sh/test-mbx-toolchain.sh
            run python3 sh/test_nightly.py
            run python3 sh/test_prove_nightly.py
            run python3 sh/test_fixture_git.py
            run python3 sh/test_dispatch_guard.py
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
