#!/usr/bin/env bash
# Write the seccomp profile cross gives i686-linux-android's container, so its
# test binaries run natively (Cross.toml's `runner = "native"`). cross's own
# profile names no architectures, so it admits only the host's x86_64 system
# calls and the 32-bit binaries die of SIGSYS. cross writes its profile only
# where none is, so this one, cross's at the revision build.yml installs with
# the 32-bit x86 architectures added, takes its place. Run it before
# `cross test --target i686-linux-android`.
# See UPSTREAM.md, "cross's i686 Android image cannot run its binaries
# natively".
#
# Usage: sh/cross-i686-seccomp.sh
set -euo pipefail

# build.yml's "Install cross" step installs this revision.
rev=a9301e91f72bba3850460512685f6b16062015ff

cd "$(dirname "${BASH_SOURCE[0]}")/.."

# Where cross looks: the target triple's directory in cargo's target directory.
dir=$(cargo metadata --format-version 1 --no-deps | jq -r .target_directory)/i686-linux-android
mkdir -p "$dir"
curl --disable --proto '=https' --fail --silent --show-error --max-time 60 \
    "https://raw.githubusercontent.com/cross-rs/cross/$rev/src/docker/seccomp.json" |
    jq '.architectures = ["SCMP_ARCH_X86_64", "SCMP_ARCH_X86", "SCMP_ARCH_X32"]' >"$dir/seccomp.json.tmp"
mv "$dir/seccomp.json.tmp" "$dir/seccomp.json"
