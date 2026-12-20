#!/usr/bin/env bash
# Check the exact version pin and byte-identical build scripts for rind and rind-low,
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

# A path build can succeed with a loose requirement that would let Cargo
# pair a published rind with a different release of its internal backend.
# Only the normal dependency ships. Tests also have a path-only dependency.
metadata=$(cargo metadata --no-deps --format-version 1 --locked)
if ! jq -e '
    .packages | INDEX(.name)
    | .rind.version == .["rind-low"].version and
      ([.rind.dependencies[] | select(.name == "rind-low" and .kind == null) | .req]
       == [("=" + .rind.version)])
' <<<"$metadata" >/dev/null; then
    echo "rind must depend on exactly its own version of rind-low" >&2
    exit 1
fi
