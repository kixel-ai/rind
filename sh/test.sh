#!/usr/bin/env bash
# Runs the tests of the named primitive families in rind and rind-tests, which
# admin/test-scope.toml maps, whatever the branch changed (`just test`).
#
# Usage: sh/test.sh FAMILY...
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
if (($# == 0)); then
    echo "usage: sh/test.sh FAMILY..." >&2
    exit 2
fi
filter=$(python3 admin/test-scope args --family "$@")
mapfile -t scoped <<<"$filter"
exec cargo nextest run -p rind -p rind-tests "${scoped[@]}" --locked --cargo-profile test-fast
