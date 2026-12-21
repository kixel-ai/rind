#!/usr/bin/env bash
# Configure one rustdoc test runner for a Cargo invocation.
doctest_env() {
    local runner=${1:?missing doctest runner}
    local raw=${CARGO_ENCODED_RUSTDOCFLAGS:-}
    local -a flags=()
    local flag skip=
    while [[ -n "$raw" ]]; do
        if [[ "$raw" == *$'\x1f'* ]]; then
            flag=${raw%%$'\x1f'*}
            raw=${raw#*$'\x1f'}
        else
            flag=$raw
            raw=
        fi
        if [[ "$skip" == 1 ]]; then
            skip=
        elif [[ "$flag" == --test-runtool || "$flag" == --test-runtool-arg ]]; then
            skip=1
        else
            flags+=("$flag")
        fi
    done
    flags+=(--test-runtool "$runner")

    # mbx adds its own rustdoc runner while test scheduling is enabled. Keep
    # its Cargo shim and compiler cache, but let the repository wrapper own
    # doctest execution and its five-minute process-group deadline.
    export MBX_SCHEDULER_TESTS=0
    CARGO_ENCODED_RUSTDOCFLAGS=
    printf -v CARGO_ENCODED_RUSTDOCFLAGS '%s\x1f' "${flags[@]}"
    CARGO_ENCODED_RUSTDOCFLAGS=${CARGO_ENCODED_RUSTDOCFLAGS%$'\x1f'}
    export CARGO_ENCODED_RUSTDOCFLAGS
}
