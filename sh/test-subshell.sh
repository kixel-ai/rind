#!/usr/bin/env bash
# Exercise sh/subshell.sh's two paths with stub `dev-shell-exec` and `nix`.
set -euo pipefail

root=$PWD

# Every file flake.nix names by a fixed path, read or built from, is one
# dev-shell-exec watches. (Member manifests read by name only name the msrv-*
# shells, so an edit there names a new, uncached shell rather than changing a
# cached one.)
while IFS= read -r file; do
    grep -qF -- "--watch $file" sh/subshell.sh || {
        echo "sh/subshell.sh does not watch $file, which flake.nix reads" >&2
        exit 1
    }
done < <(grep -oE '\./[A-Za-z][^ );"}]*' flake.nix | sed 's|^\./||' | sort -u)

stubs=$(mktemp -d)
trap 'rm -rf "$stubs"' EXIT
mkdir "$stubs/with" "$stubs/without"
# Only the stubs on PATH, so a real dev-shell-exec on the host's cannot leak in.
bash=$(command -v bash)
for tool in dev-shell-exec nix; do
    # shellcheck disable=SC2016 # The stub expands these when it runs.
    printf '#!%s\nprintf "%%s\\n" %s "$@" "wrapper=${RUSTC_WORKSPACE_WRAPPER-unset}"\n' "$bash" "$tool" >"$stubs/with/$tool"
    chmod +x "$stubs/with/$tool"
done
cp "$stubs/with/nix" "$stubs/without/nix"

expect() {
    local dir=$1 expected=$2
    shift 2
    local actual
    actual=$(RUSTC_WORKSPACE_WRAPPER='' PATH="$stubs/$dir" "$bash" "$root/sh/subshell.sh" "$@")
    [ "$actual" = "$expected" ] || {
        printf 'sh/subshell.sh %s with stubs in %s printed:\n%s\nexpected:\n%s\n' "$*" "$dir" "$actual" "$expected" >&2
        exit 1
    }
}

expect with "$(printf '%s\n' dev-shell-exec --watch Cargo.toml --watch Cargo.lock --watch site/package.json \
    --watch admin/ct-qemu-plugin.c ct-vartime -- cargo check 'a b' -- 'wrapper=')" ct-vartime -- cargo check 'a b' --
expect without "$(printf '%s\n' nix develop .#msrv-1_91 --command cargo check 'a b' -- 'wrapper=')" \
    msrv-1_91 -- cargo check 'a b' --

for bad in "-s390x -- true" "ct-vartime" "ct-vartime cargo" "ct-vartime --" ".#x -- true" "-- true"; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    if PATH="$stubs/with" "$bash" "$root/sh/subshell.sh" $bad 2>/dev/null; then
        echo "sh/subshell.sh accepted: $bad" >&2
        exit 1
    fi
done
