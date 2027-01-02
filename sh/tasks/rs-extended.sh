#!/usr/bin/env bash
# Implementation for dispatch task rs-extended.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:rs-extended)
            # What `rs` leaves to `just ci` and the nightly run, for the same
            # crates: the other targets' builds, rind's feature sets, the doc
            # tests, and the docs.
            local units=" ${QUEST_UNITS:?} " out unit targets libs
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            # The fuzz targets and the benches build in `rs-extended-full`, and
            # these crates hold nothing else.
            out=$units
            for unit in rind-fuzz rind-bench rind-bench-boring; do out=${out/ $unit / }; done
            [[ -n "${out// /}" ]] || return 0
            clippy_wrapper
            # What --tests leaves unbuilt, and so unlinted: examples,
            # binaries that set `test = false`, and a library no test links.
            # Every package is named, so Cargo unifies the features `rs` built with.
            out=$(cargo metadata --format-version 1 --no-deps --locked |
                jq -r --arg units "$units" '.packages[] | .name as $name
                    | select(($units | contains(" \($name) ")) and $name != "rind-fuzz")
                    | .targets[] | select(.kind[0] == "bin") | "--bin", .name') || return 1
            mapfile -t targets <<<"$out"
            [[ -n "$out" ]] || targets=()
            # Cargo refuses --lib of packages that have none, as `rind-tests` has not.
            # A plain assignment, so a failed query fails the task rather than
            # reading as no library.
            out=$(cargo metadata --format-version 1 --no-deps --locked |
                jq -r --arg units "$units" '.packages[] | select(any(.targets[]; .kind | index("lib")))
                    | .name as $name | select($units | contains(" \($name) ")) | "-p", $name') || return 1
            mapfile -t libs <<<"$out"
            [[ -n "$out" ]] || libs=()
            ((!${#libs[@]})) || targets+=(--lib)
            run cargo build "${packages[@]}" --tests --examples ${targets[@]+"${targets[@]}"} --locked --profile test-fast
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
                run cargo clippy -p rind --no-default-features --features alloc --lib --locked --profile test-fast -- --deny warnings
                # And without an allocator.
                run cargo clippy -p rind --no-default-features --lib --locked --profile test-fast -- --deny warnings
            fi
            # Doc tests need a library.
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
            # Without `alloc`, rind's front page links items that build leaves out.
            if [[ $units == *' rind '* ]]; then
                RUSTC_WORKSPACE_WRAPPER='' RUSTDOC="$PWD/sh/rustdoc-docsrs.sh" RUSTDOCFLAGS='--deny warnings' run cargo doc -p rind --no-default-features --no-deps --locked --profile test-fast
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
