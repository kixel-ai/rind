#!/usr/bin/env bash
# Fail unless rind and rind-low package the same build script, byte for byte,
# so both crates set the same cfgs on every target (rind/build.rs says why
# they share no `links` key instead).
#
# Usage: sh/build-rs-copies.sh
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
if ! cmp -s rind/build.rs rind-low/build.rs; then
    echo "rind/build.rs and rind-low/build.rs differ; copy one over the other" >&2
    diff -u rind/build.rs rind-low/build.rs >&2 || true
    exit 1
fi
