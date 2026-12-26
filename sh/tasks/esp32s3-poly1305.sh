#!/usr/bin/env bash
# Implementation for dispatch task esp32s3-poly1305.
# shellcheck disable=SC2154 # globals are initialized by sh/dispatch.sh
task() {
    case "$1:$2" in
        check:esp32s3-poly1305)
            # The scan of both ESP32-S3 targets at opt-level 3, s, and z, with
            # the esp toolchain flake.nix pins. The shell exists only on x86_64
            # Linux, so other hosts skip the scan. So does check.yml's nightly
            # run with no base: the weekly
            # esp32s3-poly1305 workflow scans main in the same shell, so
            # the nightly would only repeat it, from a cold Nix store.
            if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
                echo "esp32s3-poly1305: skipped because the Nix shell requires x86_64 Linux; the x86_64 merge-queue Build job and the weekly esp32s3-poly1305 workflow run the scan" >&2
            elif [[ "${QUEST_TIER:-}" == nightly && -z "${QUEST_BASE:-}" ]]; then
                echo "esp32s3-poly1305: skipped in an --all run; the weekly esp32s3-poly1305 workflow scans main" >&2
            else
                link_target
                run sh/subshell.sh esp32s3 -- admin/esp32s3-poly1305
            fi
            ;;
        *)
            echo "error: $1 has no step for $2" >&2
            return 2
            ;;
    esac
}
