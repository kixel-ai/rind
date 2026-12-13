#!/usr/bin/env bash
# Run a command in one of flake.nix's named dev shells, from the workspace root:
# `sh/subshell.sh <subshell> -- <command> [args...]`.
#
# With dotfiles' `dev-shell-exec` on PATH, it reuses the checkout's cached
# `nix print-dev-env` script and evaluates the flake only when the shell may
# have changed; otherwise it runs `nix develop .#<subshell> --command`, as
# hosted CI does.
set -euo pipefail

if [ $# -lt 3 ] || [ "$2" != -- ] || [[ ! $1 =~ ^[A-Za-z0-9][A-Za-z0-9_-]*$ ]]; then
    echo "usage: sh/subshell.sh <subshell> -- <command> [args...]" >&2
    exit 2
fi
subshell=$1
shift 2

if command -v dev-shell-exec >/dev/null 2>&1; then
    # Files flake.nix reads or builds from besides itself and flake.lock, so an
    # uncommitted edit renews the cache (sh/test-subshell.sh checks this list).
    exec dev-shell-exec \
        --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
        --watch admin/ct-qemu-plugin.c \
        "$subshell" -- "$@"
fi
exec nix develop ".#$subshell" --command "$@"
