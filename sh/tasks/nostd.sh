#!/usr/bin/env bash
# Implementation for dispatch task nostd.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:nostd)
            # rind and rind-ring without `alloc`, which needs no allocator,
            # rind-ring with it, which gates RSA, and
            # rind-rustls without `std`, which gates what it gates in rustls,
            # with and without `tls12`; rind-aws-lc-rs has no `std` to turn
            # off. Build and lint x86_64-unknown-none for the same reasons
            # as check:cross.
            local nostd='--cfg getrandom_backend="custom"' args
            for args in 'rind --no-default-features' 'rind-ring --no-default-features' 'rind-ring --features=alloc' \
                'rind-rustls --no-default-features' 'rind-rustls --no-default-features --features=tls12' \
                rind-aws-lc-rs; do
                # shellcheck disable=SC2086 # each row is a package and its flags
                RUSTFLAGS="$nostd" run cargo clippy --lib --locked --target x86_64-unknown-none -p $args -- --deny warnings
            done
            RUSTFLAGS="$nostd --deny warnings" run cargo build --lib --locked --target x86_64-unknown-none \
                -p rind-ring -p rind-rustls -p rind-aws-lc-rs --no-default-features \
                --features=rind-ring/alloc,rind-rustls/tls12,rind-aws-lc-rs/ring-io,rind-aws-lc-rs/ring-sig-verify
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
