#!/usr/bin/env bash
# Run every selected target even if another crashes. The download contains
# one directory per artifact, including the build for this tier.
set -euo pipefail

tier=${1:?expected replay tier}
shift
: "${1:?expected at least one target}"
timeout=30
case $tier in
    x86_64-sde*)
        # SDE emulates every instruction, so an input takes tens of times what
        # it does natively.
        timeout=300
        ;;
esac

case $tier in
    portable) artifact_tier=portable ;;
    portable-limb32) artifact_tier='portable-limb32' ;;
    *) artifact_tier=${tier%%-*} ;;
esac

failed=0
for target; do
    bin=inputs/fuzz-targets-$artifact_tier/$target
    native=inputs/fuzz-corpus-$target
    artifacts=fuzz/artifacts/$target
    flags=(-timeout="$timeout" -rss_limit_mb=2048 -artifact_prefix="$artifacts/")
    chmod +x "$bin"
    mkdir -p "$artifacts"
    if [[ ! -d $native ]]; then
        echo "::error::missing $native" >&2
        failed=1
        continue
    fi
    if [[ $tier != portable && $tier != portable-limb32 ]]; then
        sh/fuzz-replay.sh "$tier" "$bin" "$native" "${flags[@]}" || failed=1
        continue
    fi

    portable=fuzz/corpus-portable/$target
    echo "==> replaying $target on $tier" >&2
    if ! "$bin" -runs=0 "${flags[@]}" "$portable" "$native"; then
        failed=1
        continue
    fi
    [[ $tier == portable ]] || continue
    case $target in
        kx | sign | verify | kem | symmetric_kdf) ;;
        *) continue ;;
    esac
    # libFuzzer writes new inputs only to its first corpus. Minimize that
    # corpus independently so x86_64 coverage never prunes portable inputs.
    if "$bin" -max_total_time=180 -print_final_stats=1 "${flags[@]}" "$portable" "$native"; then
        mkdir minimized
        "$bin" -merge=1 "${flags[@]}" minimized "$portable"
        rm -r "$portable"
        mv minimized "$portable"
    else
        failed=1
    fi
done
exit "$failed"
