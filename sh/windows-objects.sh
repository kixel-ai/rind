#!/usr/bin/env bash
# Build rind's release library for a Windows target, and leave its rlib and
# rustc's assembly in DIR/TARGET for `admin/pe-bytes --windows DIR` to read.
# build.yml's Windows jobs run this with MSVC's toolchain. TARGET defaults to the
# host's. The flags are the ones admin/apple-bytes builds the Linux library with.
#
# Usage: sh/windows-objects.sh DIR [TARGET]
set -euo pipefail

out=${1:?usage: sh/windows-objects.sh DIR [TARGET]}
target=${2:-$(rustc --print host-tuple)}
mkdir -p "$out"
out=$(cd "$out" && pwd)/$target
cd "$(dirname "${BASH_SOURCE[0]}")/.."

build=target/windows-objects
# An earlier build's files would be copied with this one's.
rm -rf "${build:?}/$target" "$out"
cargo rustc -p rind --lib --release --locked --target "$target" --target-dir "$build" -- --emit=asm -C codegen-units=16
mkdir "$out"
cp "$build/$target"/release/deps/{librind-*.rlib,rind-*.s} "$out/"
