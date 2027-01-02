#!/usr/bin/env bash
# Implementation for dispatch task rs.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:rs)
            # The local loop leaves out rind's dependents on a change to its
            # private low-level code (sh/select.sh), and runs only rind's
            # tests for the primitive families the diff touches
            # (admin/test-scope), leaving out the dependents then too; ci
            # runs every test.
            local rest=() scoped=() filter='' i out
            # A plain assignment, so a failed selection fails the module
            # rather than reading as no packages, the workspace.
            out=$(rs_select) || return 1
            mapfile -t packages < <(printf '%s' "$out")
            for ((i = 0; i < ${#packages[@]}; i++)); do
                if [[ "${packages[i]}" == -p && "${packages[i + 1]:-}" =~ ^rind(-tests)?$ ]]; then
                    i=$((i + 1))
                else
                    rest+=("${packages[i]}")
                fi
            done
            filter=$(rs_scope "${packages[@]}") || return 1
            # A change the map scopes alters no public signature, so rind's
            # dependents still compile against it, and rind's own tests, its
            # differential ones among them, cover what it does: only the
            # crates the diff changes outside rind, and their dependents, run.
            # Not for a change to a file other than Rust source, such as a
            # key under rind/src/high/ the fuzz targets include.
            if [[ -n "$filter" ]] && ! grep '^rind/' "$changed" | grep -v '\.rs$' >/dev/null; then
                grep -vE '^(rind|rind-tests)/' "$changed" >"$logs/rs.outside" || true
                mapfile -t rest < <(sh/select.sh "$logs/rs.outside")
            fi
            rustfmt_changed --check
            clippy_wrapper
            # A unit test admin/test-scope.toml names may have been renamed by
            # an edit that selects no `scope` module. Listed with the package
            # and target arguments of the run that tests rind, so the two
            # share a build, and one Cargo run builds rind's library tests
            # beside its integration tests rather than before them. A scoped
            # run's arguments end with its `-E` filter, which the listing
            # leaves out so it sees every unit test. One that only edits
            # integration tests has no unit tests to list.
            if [[ -n "$filter" ]]; then
                mapfile -t scoped <<<"$filter"
                [[ "${scoped[0]}" != --lib ]] || run python3 admin/test-scope units -p rind -p rind-tests "${scoped[@]:0:${#scoped[@]}-2}"
            elif names rind "${packages[@]}"; then
                run python3 admin/test-scope units "${packages[@]}" --tests
            fi
            # nextest runs the test binaries in parallel but not doc tests. Like
            # `cargo test`, it passes a selection with no tests.
            if [[ -n "$filter" ]]; then
                # The other crates in a run of their own, so the filter never
                # drops their tests.
                run cargo nextest run -p rind -p rind-tests "${scoped[@]}" --locked --no-tests=warn --cargo-profile test-fast
                if ((${#rest[@]} > 0)); then
                    run cargo nextest run "${rest[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast
                fi
            else
                run cargo nextest run "${packages[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast
            fi
            ;;
        task:rs)
            # The merge queue's Rust tests, of exactly the crates Quest
            # selected, with a JUnit report it splits into each crate's pass.
            # nextest writes it under the target directory, which mbx may put
            # outside the checkout.
            local junit=target/quest/rs-junit.xml report
            local units=" ${QUEST_UNITS:?} "
            # shellcheck disable=SC2206 # Quest's `-p <package ID>` pairs
            packages=(${QUEST_CARGO_PACKAGES:?})
            clippy_wrapper
            # A unit test admin/test-scope.toml names may have been renamed by
            # an edit that selects no `scope` task. Listed with the run's
            # package and target arguments, so the two share a build.
            if [[ "$units" == *" rind "* ]]; then
                run python3 admin/test-scope units "${packages[@]}" --tests
            fi
            report=$(cargo metadata --format-version 1 --no-deps --locked | jq -er .target_directory)/nextest/quest/junit.xml
            rm -f "$junit" "$report"
            # The adapters without their default features, which no other build
            # here turns off, so an item only those use is dead code there.
            if [[ "$units" == *" rind "* || "$units" == *" rind-ring "* ]]; then
                run cargo clippy -p rind-ring --no-default-features --lib --locked --profile test-fast -- --deny warnings
                run cargo clippy -p rind-ring --no-default-features --features alloc --lib --locked --profile test-fast -- --deny warnings
            fi
            if [[ "$units" == *" rind "* || "$units" == *" rind-rustls "* ]]; then
                run cargo clippy -p rind-rustls --no-default-features --lib --locked --profile test-fast -- --deny warnings
                run cargo clippy -p rind-rustls --no-default-features --features tls12 --lib --locked --profile test-fast -- --deny warnings
            fi
            run cargo nextest run "${packages[@]}" --tests --locked --no-tests=warn --cargo-profile test-fast --profile quest
            mkdir -p "${junit%/*}"
            cp "$report" "$junit"
            ;;
        fix:rs)
            mapfile -t packages < <(sh/select.sh "$changed" "$all")
            rustfmt_changed
            run cargo clippy "${packages[@]}" --all-targets --fix --allow-dirty --allow-staged
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
