#!/usr/bin/env bash
# Exercise both private and public callers through the ABI trampoline.
set -euo pipefail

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
exec cargo nextest run -p rind -p rind-low -p rind-tests --tests --target "$target" --locked "${profile[@]}"
