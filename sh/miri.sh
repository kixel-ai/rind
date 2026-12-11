#!/usr/bin/env bash
# Run Miri on the tests that exercise `rind`'s portable/generic `unsafe` code:
# `ReuseCache`, `WaitOnce`, `zeroise`, `Argon2Memory`, `poly1305_32`, `hide`,
# `low::portable`, and `fips_rng`. Runs in minutes instead of hours, without a
# manual slow-test exclusion list.
set -euo pipefail

target=${1:-}
if [[ -z "$target" ]]; then
    echo "usage: sh/miri.sh TARGET" >&2
    exit 1
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

export RUSTFLAGS='--cfg rind_portable --cfg curve25519_dalek_backend="serial"'
export MIRIFLAGS=-Zmiri-disable-isolation

# The tests covering every `unsafe` module compiled on the portable backend.
# `fork_during_self_test` calls `fork`, which Miri does not support.
filter=$(
    cat <<'EOF'
test(/^low::generic::(reuse_cache|wait_once|zeroise)::/)
| test(/^low::generic::poly1305_32::tests::(rfc8439|finish_carries_far|split_updates)$/)
| test(/^low::generic::poly1305_32::zeroing::/)
| test(/^low::portable::/)
| test(/^fips_rng::tests::(cast_passes|fills_across_requests|threads_come_and_go)$/)
| test(=mid::argon2::tests::rfc9106_vector)
| test(=mid::aes::tests::counter_bits_match_model)
| test(=high::digest::tests::rfc1321)
EOF
)

cargo miri nextest run -p rind --locked --target "$target" --lib --no-fail-fast --no-tests=fail -E "$filter"
