#!/usr/bin/env bash
# Implementation for dispatch task rs-extended.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:rs-extended)
            # What `rs` leaves to `just ci` and the nightly run, for the same
            # crates: the other targets' builds, rind's feature sets, the doc
            # tests, and the docs.
            local units=" ${QUEST_UNITS:?} " out
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            clippy_wrapper
            # What --tests leaves unbuilt, and so unlinted: benches, examples,
            # binaries that set `test = false`, such as the fuzz targets, and a
            # library no test links.
            run cargo build "${packages[@]}" --all-targets --locked --profile test-fast
            if [[ "$units" == *" rind "* || "$units" == *" rind-tests "* ]]; then
                # rind's `zeroize` feature, whose impls the zeroing test holds
                # to their claim: it requires `ZeroizeOnDrop` of every type it
                # checks.
                run cargo nextest run -p rind-tests --features zeroize --test zeroing --locked --cargo-profile test-fast
                # rind without the algorithms its features hold, as the
                # adapters build it: no combination may leave dead code, a key
                # of an algorithm left out is refused by its feature's name,
                # and the other signature types' encodings fit its smaller
                # buffers. rind has no bench or example, so --tests builds all
                # its targets.
                run cargo nextest run -p rind -p rind-tests --no-default-features --tests --locked --cargo-profile test-fast -E 'test(high::signature::)'
                for features in ml-dsa slh-dsa; do
                    run cargo clippy -p rind --no-default-features --features "$features" --lib --locked --profile test-fast -- --deny warnings
                done
                # rind's `__ctgrind` hooks, and crabgrind's bindgen build
                # dependency, which only ctgrind.yml otherwise builds. bindgen
                # accepts syn and prettyplease releases that don't compile
                # together, so a lockfile update can pair them. Its build
                # script needs libclang. Use the workflow's minimal toolchain
                # on Linux, which has no clippy. macOS has Xcode's libclang.
                if [[ $(uname -s) == Linux ]]; then
                    RUSTC_WORKSPACE_WRAPPER='' run sh/subshell.sh ctgrind -- cargo check -p rind -p rind-tests --features __ctgrind --lib --tests --locked
                    # The adapters as `admin/ctgrind adapters` builds them.
                    RUSTC_WORKSPACE_WRAPPER='' run sh/subshell.sh ctgrind -- cargo check --workspace --exclude rind --exclude rind-tests --exclude rind-loom --features rind/__ctgrind --lib --test it --locked
                else
                    run cargo clippy -p rind -p rind-tests --features __ctgrind --lib --tests --locked --profile test-fast -- --deny warnings
                fi
            fi
            # Doc tests need a library.
            # A plain assignment, so a failed query fails the task rather than
            # reading as no library.
            out=$(cargo metadata --format-version 1 --no-deps --locked |
                jq -r --arg units "$units" '.packages[] | select(any(.targets[]; .kind | index("lib")))
                    | .name as $name | select($units | contains(" \($name) ")) | "-p", $name') || return 1
            mapfile -t libs <<<"$out"
            [[ -n "$out" ]] || libs=()
            ((${#libs[@]})) || return 0
            # Keep the all-targets package set for feature unification.
            # Cargo skips non-libraries for --doc, but dropping them here
            # rebuilds shared dependencies with fewer features. Time only
            # the executables rustdoc launches, including their children.
            (
                doctest_env "$PWD/sh/doctest.sh"
                run cargo test "${packages[@]}" --locked --doc --profile test-fast
            )
            # A broken or private intra-doc link renders as plain text on
            # docs.rs, whose cfg this build sets. Its dependencies build in check mode, which the tests'
            # build never shares, so clippy there would only cost.
            RUSTC_WORKSPACE_WRAPPER='' RUSTDOC="$PWD/sh/rustdoc-docsrs.sh" RUSTDOCFLAGS='--deny warnings' run cargo doc "${libs[@]}" --no-deps --locked --profile test-fast
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
