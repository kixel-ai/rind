#!/bin/sh
# Append flags to Cargo's highest-priority Rust flag source.
append_rustflags() {
    rustflags_targets=$1
    shift
    if [ "${CARGO_ENCODED_RUSTFLAGS+x}" ]; then
        rustflags_separator=$(printf '\037')
        for rustflag do
            CARGO_ENCODED_RUSTFLAGS="${CARGO_ENCODED_RUSTFLAGS:+$CARGO_ENCODED_RUSTFLAGS$rustflags_separator}$rustflag"
        done
        export CARGO_ENCODED_RUSTFLAGS
    elif [ "${RUSTFLAGS+x}" ]; then
        export RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }$*"
    else
        for rustflags_target in $rustflags_targets; do
            rustflags_name=CARGO_TARGET_$(printf '%s' "$rustflags_target" | tr '[:lower:].-' '[:upper:]__')_RUSTFLAGS
            rustflags_current=$(printenv "$rustflags_name" || :)
            export "$rustflags_name=${rustflags_current:+$rustflags_current }$*"
        done
    fi
}
