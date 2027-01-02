#!/usr/bin/env bash
# Implementation for dispatch task rs-extended-full.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:rs-extended-full)
            # What `rs-extended` leaves to the nightly run, for the same crates.
            local units=" ${QUEST_UNITS:?} "
            clippy_wrapper
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            run cargo build "${packages[@]}" --all-targets --locked --profile test-fast
            if [[ "$units" == *" rind "* || "$units" == *" rind-tests "* ]]; then
                # Compile the instrumentation on the host without starting Valgrind.
                (
                    source sh/rustflags.sh
                    target=${CARGO_BUILD_TARGET:-host-tuple}
                    if [[ $target == host-tuple ]]; then
                        target=$(rustc --print host-tuple)
                    fi
                    append_rustflags "$target" --cfg=rind_ctgrind
                    if [[ $(uname -s) == Linux ]]; then
                        RUSTC_WORKSPACE_WRAPPER='' run cargo check -p rind -p rind-tests --lib --tests --locked
                        RUSTC_WORKSPACE_WRAPPER='' run sh/crates.sh adapter -- cargo check --lib --test it --locked
                    else
                        run cargo clippy -p rind -p rind-tests --lib --tests --locked --profile test-fast -- --deny warnings
                    fi
                )
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
