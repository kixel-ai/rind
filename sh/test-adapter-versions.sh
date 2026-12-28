#!/usr/bin/env bash
# Exercise sh/adapter-versions.sh on a fixture workspace.
set -euo pipefail

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
mkdir "$fixture/sh"
cp sh/adapter-versions.sh "$fixture/sh/"
cd "$fixture"
printf '[workspace]\nresolver = "3"\nmembers = ["rind*"]\n' >Cargo.toml

# crate NAME VERSION [MANIFEST LINES]
crate() {
    mkdir -p "$1/src"
    printf '[package]\nname = "%s"\nversion = "%s"\nedition = "2024"\n%s\n' "$1" "$2" "${3:-}" >"$1/Cargo.toml"
    touch "$1/src/lib.rs"
}

# note PACKAGE VERSION
note() { printf 'body = """{%% if package == "%s" and version == "%s" %%}Note.{%% endif %%}"""\n' "$1" "$2" >.release-plz.toml; }

# expect ERROR, or with an empty one, a pass
expect() {
    local out status=0
    out=$(sh/adapter-versions.sh 2>&1) || status=$?
    if [[ "$out" != "$1" || $status != $((${#1} > 0)) ]]; then
        printf 'expected: %s\ngot %d: %s\n' "${1:-a pass}" "$status" "$out" >&2
        exit 1
    fi
}

crate rind 0.10.0 $'[dev-dependencies]\nring = "0.17"\naws-lc-rs = "1"'
crate rind-tests 0.0.0 $'publish = false\n[dependencies]\nring = "0.17"'
crate rind-dimpl 0.9.1 $'[dependencies]\ndimpl = "0.9"'
note rind 0.10.0
expect ""
# A failed release-note scan must fail the script even if the last jq succeeds.
mv .release-plz.toml notes
if sh/adapter-versions.sh 2>/dev/null; then
    echo "accepted a missing .release-plz.toml" >&2
    exit 1
fi
mv notes .release-plz.toml
note rind 0.11.0
expect ""

note rind 0.9.0
expect ".release-plz.toml: delete the note for rind 0.9.0, which shipped before 0.10.0"
note rnid 0.10.0
expect ".release-plz.toml: a note names rnid, which is no crate here"
note rind 0.10.0

for kind in dependencies build-dependencies 'target."cfg(unix)".dependencies'; do
    crate rind 0.10.0 "[$kind]"$'\nother = { package = "aws-lc-sys", version = "0.30", optional = true }'
    expect "rind: depends on aws-lc-sys outside its tests, which rind replaces"
done
crate rind 0.10.0

crate rind-dimpl 0.8.0 $'[dependencies]\ndimpl = "0.9"'
expect "rind-dimpl 0.8.0: version must begin with 0.9, the breaking part of dimpl ^0.9"
