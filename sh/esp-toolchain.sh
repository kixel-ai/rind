#!/usr/bin/env bash
# Install the ESP32-S3 toolchain that admin/esp32s3-poly1305 and
# admin/esp32s3-sha256-layout use: the esp rustc the board image builds with
# (1.97.0.0, 8ea53bcd7), its rust-src, and the xtensa-esp-elf binutils.
#
# Usage: sh/esp-toolchain.sh
#
# It installs under $RIND_ESP_ROOT (default ~/.espressif), where both scripts
# look, and does nothing when that root already holds the pinned rustc and
# binutils, so a runner that keeps the directory downloads once. Each
# download is checked against the SHA-256 published with its pinned GitHub
# release asset before any of it is extracted or run.
set -euo pipefail

if (($# > 0)); then
    echo "usage: sh/esp-toolchain.sh" >&2
    exit 2
fi

root=${RIND_ESP_ROOT:-$HOME/.espressif}
host=x86_64-unknown-linux-gnu
nightly=$root/rust-nightly-$host
rustc=$nightly/rustc/bin/rustc
gcc=$root/xtensa-esp-elf/bin/xtensa-esp32s3-elf-gcc
version=1.97.0.0

if [[ "$(uname -sm)" != "Linux x86_64" ]]; then
    echo "esp-toolchain: this installs the $host toolchain only" >&2
    exit 1
fi

if [[ -x "$rustc" && -x "$gcc" && -d "$nightly/rustc/lib/rustlib/src/rust/library/core" ]] &&
    "$rustc" --version | grep -qF "($version)"; then
    echo "esp-toolchain: $root already holds rustc $version"
    exit 0
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$root"

base=https://github.com/esp-rs/rust-build/releases/download/v$version
curl -fsSL -o "$work/rust.tar.xz" "$base/rust-$version-$host.tar.xz"
curl -fsSL -o "$work/rust-src.tar.xz" "$base/rust-src-$version.tar.xz"
curl -fsSL -o "$work/xtensa.tar.xz" \
    https://github.com/espressif/crosstool-NG/releases/download/esp-16.1.0_20260609/xtensa-esp-elf-16.1.0_20260609-x86_64-linux-gnu.tar.xz
# SHA-256 digests published with these pinned GitHub release assets. Verify
# all downloads before extracting or executing any of them.
(
    cd "$work"
    sha256sum -c <<'EOF'
a99bfee69221e9ff6d86388f6811ee688cd405e6a0400a3cd1784e8d463e9d99  rust.tar.xz
568d688b9f8f332ec4d04657544fad23e99ce11e9e6cf5835979e68a28c68b73  rust-src.tar.xz
f708752ebb35cab21f184b2574114ed1187619db0edb8a4ba913c06ca2fa675e  xtensa.tar.xz
EOF
)

tar -xJf "$work/rust.tar.xz" -C "$root"
tar -xJf "$work/xtensa.tar.xz" -C "$root"
if [[ ! -x "$gcc" ]]; then
    found=$(find "$root" -type f -name xtensa-esp32s3-elf-gcc | head -1)
    test -n "$found"
    ln -sfn "$(dirname "$(dirname "$found")")" "$root/xtensa-esp-elf"
fi
src=$work/src
mkdir "$src"
tar -xJf "$work/rust-src.tar.xz" -C "$src"
core=$(find "$src" -type d -path '*/library/core' | head -1)
test -n "$core"
rust_src=$(dirname "$(dirname "$core")")
sys=$nightly/rustc/lib/rustlib/src
mkdir -p "$sys"
rm -rf "$sys/rust"
cp -a "$rust_src" "$sys/rust"
stdlib=$nightly/rust-std-$host/lib/rustlib/$host/lib
ln -sfn "$stdlib" "$nightly/rustc/lib/rustlib/$host/lib"
"$rustc" --version
"$gcc" --version
