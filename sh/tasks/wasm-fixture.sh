#!/usr/bin/env bash
# Implementation for dispatch task wasm-fixture.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        task:wasm-fixture | check:wasm)
            # Each published adapter.
            local adapters adapter_args
            adapter_args=$(sh/crates.sh adapter)
            read -ra adapters <<<"$adapter_args"
            # The fixture adds the browser features a caller supplies.
            run cargo clippy -p wasm-fixture "${adapters[@]}" --lib --locked --target wasm32-unknown-unknown -- --deny warnings
            [[ "$2" != wasm-fixture ]] || return 0
            run cargo clippy "${adapters[@]}" --lib --locked --target wasm32-wasip2 -- --deny warnings
            # The tests `just wasm` runs, without the differential ones.
            run cargo clippy -p rind-rustls -p rind-ring --lib --tests --locked --target wasm32-wasip2 -- --deny warnings
            # rind-ring's tests also take ring's browser feature.
            run cargo clippy -p rind-ring --lib --test ring --locked --target wasm32-unknown-unknown \
                --features wasm32_unknown_unknown_js -- --deny warnings
            # And the tests `just wasm` runs there.
            run cargo clippy -p rind-rustls --lib --tests --locked --target wasm32-unknown-unknown -- --deny warnings
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
