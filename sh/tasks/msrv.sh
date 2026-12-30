#!/usr/bin/env bash
# Implementation for dispatch task msrv.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:msrv)
            # An adapter whose upstream needs a newer Rust declares that
            # rust-version instead, which its users need anyway, so it is
            # checked on its own version, in a msrv-<version> shell (`.` as
            # `_`) that flake.nix must define, on every run; without one this
            # fails. An unpublished crate with its own rust-version is left
            # out, since no user builds it on that version. A published crate
            # with no rust-version is an error.
            local own args=() versions=() name version
            # Plain assignments, so a failing cargo or jq stops the module.
            own=$(cargo metadata --format-version 1 --no-deps --locked)
            own=$(jq -r '(.packages[] | select(.name == "rind") | .rust_version) as $v
                | .packages[] | select(.rust_version != $v)
                | if .publish == [] then "\(.name) -"
                  elif .rust_version == null then error("\(.name) is published but declares no rust-version")
                  else "\(.name) \(.rust_version)" end' <<<"$own" | LC_ALL=C sort)
            # A crate with its own version is checked below.
            args=(--workspace)
            while read -r name version; do
                [[ -z "$name" ]] || args+=(--exclude "$name")
            done <<<"$own"
            # Then rind and rind-rustls on each other backend, in the same
            # shell. i686 has only the portable one.
            # shellcheck disable=SC2016 # The inner shell expands these.
            run sh/subshell.sh msrv -- bash -euo pipefail -c '
                cargo check "$@" --locked
                for target in aarch64-unknown-linux-gnu armv7-unknown-linux-gnueabihf i686-unknown-linux-gnu; do
                    cargo check -p rind -p rind-rustls --lib --locked --target "$target"
                done
            ' msrv "${args[@]}"
            # One check per declared version. cargo keys its outputs by rustc
            # version, so these share target/ with the check above without
            # rebuilding each other's.
            mapfile -t versions < <(awk 'NF == 2 && $2 != "-" { print $2 }' <<<"$own" | sort -u)
            for version in "${versions[@]}"; do
                mapfile -t args < <(awk -v version="$version" '$2 == version { print "-p"; print $1 }' <<<"$own")
                run sh/subshell.sh "msrv-${version//./_}" -- cargo check "${args[@]}" --locked
            done
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
