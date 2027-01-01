#!/usr/bin/env bash
# Implementation for dispatch task cross-tests.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:cross-tests)
            # In the shell whose C toolchain builds the tests' aws-lc-rs
            # dev-dependency, so test code that only aarch64 compiles is
            # checked before it lands. Use release because nixpkgs' cross gcc
            # warns about _FORTIFY_SOURCE at -O0, which fails aws-lc's
            # compiler probes. nightly.yml skips this: its lints suite runs
            # clippy over the same crates and targets on an aarch64 runner.
            if [[ $(uname -s) != Linux ]]; then
                echo "cross-tests: skipped, since its dev shell is Linux-only" >&2
                return 0
            fi
            run sh/subshell.sh aarch64 -- cargo clippy -p rind -p rind-tests --all-targets --locked --release \
                --target aarch64-unknown-linux-gnu -- --deny warnings
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
