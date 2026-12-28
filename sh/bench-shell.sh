#!/usr/bin/env bash
# GitHub Actions custom shell for bench.yml's native and legacy steps.
# A step's shell field cannot use the runner context.
set -euo pipefail

case "$RUNNER_ENVIRONMENT" in
    self-hosted) exec nix develop .#bench-native --command bash -eo pipefail "$1" ;;
    github-hosted) exec bash --noprofile --norc -eo pipefail "$1" ;;
    *) echo "Unknown runner environment: $RUNNER_ENVIRONMENT" >&2; exit 1 ;;
esac
