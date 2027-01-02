#!/usr/bin/env bash
# Build rind's release library for a Windows target, and leave its rlib and
# rustc's assembly in a new DIR/TARGET for `admin/pe-bytes --windows DIR` to read.
# build.yml's Windows jobs run this with MSVC's toolchain. TARGET defaults to the
# host's. The flags are the ones admin/apple-bytes builds the Linux library with.
#
# Usage: sh/windows-objects.sh DIR [TARGET]
set -euo pipefail

out=${1:?usage: sh/windows-objects.sh DIR [TARGET]}
target=${2:-$(rustc --print host-tuple)}
case $target in
    x86_64-pc-windows-msvc | aarch64-pc-windows-msvc) ;;
    *) echo "sh/windows-objects.sh: no Windows library is compared for $target" >&2; exit 2 ;;
esac
mkdir -p "$out"
out=$(cd "$out" && pwd)/$target
# Another build's files would be read as this one's.
[[ ! -e "$out" && ! -L "$out" ]] || { echo "sh/windows-objects.sh: $out already exists" >&2; exit 2; }
cd "$(dirname "${BASH_SOURCE[0]}")/.."

build=target/windows-objects
# An earlier build's files would be copied with this one's.
rm -rf "${build:?}/$target"
cargo rustc -p rind --lib --release --locked --target "$target" --target-dir "$build" -- --emit=asm -C codegen-units=16
mkdir "$out"
cp "$build/$target"/release/deps/{librind-*.rlib,rind-*.s} "$out/"
