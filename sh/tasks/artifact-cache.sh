#!/usr/bin/env bash
# shellcheck disable=SC2154 # sh/dispatch.sh owns and removes $logs
task() {
    case "$1:$2" in
        check:artifact-cache)
            run python3 admin/lake-cache-sync-test
            run sh/subshell.sh artifact-cache -- node --test admin/artifact-cache/*.test.mjs

            # Both invocation forms must prepare a real toolchain cache.
            local out toolchain slean=vjeux--slean---v4.36.0-slean.1.0.0
            out=$(run nix build --no-link --print-out-paths .#lake-cache-sync)
            export ELAN_HOME="$logs/elan" LAKE_CACHE_SCRATCH_DIR="$logs/scratch" XDG_STATE_HOME="$logs/state"
            toolchain="$ELAN_HOME/toolchains/test"
            mkdir -p "$toolchain/bin" "$LAKE_CACHE_SCRATCH_DIR"
            touch "$toolchain/bin/lake"
            # And a slean scope the last sync recorded.
            mkdir -p "$XDG_STATE_HOME/lake-cache-sync/$slean"
            touch "$XDG_STATE_HOME/lake-cache-sync/$slean/used"
            run "$out/bin/lake-cache-sync" --prepare-scratch
            [[ "$toolchain/lake/cache" -ef "$LAKE_CACHE_SCRATCH_DIR/test" ]]
            [[ -d "$LAKE_CACHE_SCRATCH_DIR/$slean" ]]
            rm "$toolchain/lake/cache"
            run python3 "$out/bin/lake-cache-sync" --prepare-scratch
            [[ "$toolchain/lake/cache" -ef "$LAKE_CACHE_SCRATCH_DIR/test" ]]
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
