#!/usr/bin/env bash
# Exercise rind's assembly calls through the ABI trampoline, from its unit
# tests and rind-tests.
#
# Usage: sh/abi-check.sh [--lib | --families "[FAMILY...]"] [TARGET [COMMAND...]]
#
# --lib runs rind's unit tests alone, which hold the inventory of routines and
# reach every call site that rind-tests does: `just ci` and the merge queue run
# it, and the nightly checks run both suites. --families runs only the unit
# tests of those primitive families (admin/test-scope), or if none are named, of
# the ones the branch changed, for the local loop (`just abi-check`). COMMAND runs with the trampoline's
# flags instead of the tests.
set -euo pipefail

tests=(-p rind -p rind-tests --tests)
if [[ ${1:-} == --lib ]]; then
    tests=(-p rind --lib)
    shift
elif [[ ${1:-} == --families ]]; then
    read -ra families <<<"${2?--families takes a list}"
    shift 2
    if ((${#families[@]})); then
        filter=$(python3 admin/test-scope lib --family "${families[@]}")
    else
        changed=$(mktemp)
        trap 'rm -f "$changed"' EXIT
        base=$(sh/changed.sh --merge-base)
        sh/changed.sh "$base" >"$changed"
        filter=$(python3 admin/test-scope lib "$changed" "$base")
        rm -f "$changed"
        trap - EXIT
    fi
    # No filter means that any test may be affected.
    tests=(-p rind --lib ${filter:+-E "$filter"})
fi
target=${1:-$(rustc --print host-tuple)}
flags=CARGO_TARGET_$(echo "$target" | tr '[:lower:]-' '[:upper:]_')_RUSTFLAGS
# Cargo ignores target flags when either global override is present.
if [[ ${CARGO_ENCODED_RUSTFLAGS+x} ]]; then
    export CARGO_ENCODED_RUSTFLAGS="${CARGO_ENCODED_RUSTFLAGS:+$CARGO_ENCODED_RUSTFLAGS$'\x1f'}--cfg=rind_abi_check"
elif [[ ${RUSTFLAGS+x} ]]; then
    export RUSTFLAGS="$RUSTFLAGS --cfg rind_abi_check"
else
    export "$flags=${!flags:-} --cfg rind_abi_check"
fi

# Intel SDE archives its binaries once for all the CPU models.
if (( $# > 1 )); then
    shift
    exec "$@"
fi
profile=(--cargo-profile test-fast)
if [[ $target == armv7-* ]]; then
    # QEMU needs an optimized build with the debug checks kept.
    export CARGO_PROFILE_RELEASE_DEBUG_ASSERTIONS=true CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true
    export NEXTEST_PROFILE=emulated QEMU_CPU=max
    profile=(--release)
fi
exec cargo nextest run "${tests[@]}" --target "$target" --locked "${profile[@]}"
