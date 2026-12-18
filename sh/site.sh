#!/usr/bin/env bash
# Build site/ from its frozen lockfile after its unit tests, check the output's
# pages, policy, and links (site/scripts/check.ts). Reading crates.io's index
# and the adapters' published READMEs (site/src/lib/registry.ts) needs the
# network.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/../site"
bun install --frozen-lockfile
bun test
bun run build
