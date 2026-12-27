#!/usr/bin/env bash
# Verify each published rind-<consumer> adapter's version begins with the
# breaking part of the upstream version it adapts: major.minor below 1.0, major
# from 1.0 on. The upstream version is the adapter's requirement on the
# dependency named after it, or `package.metadata.rind.upstream` for an adapter
# that implements its upstream's API without depending on it, as rind-ring does.
#
# Also refuse a release note in .release-plz.toml for a version older than its
# crate's, which has shipped, and a published crate that depends on a library
# rind replaces outside its tests.
#
# Usage: sh/adapter-versions.sh [--list]
#
# --list prints the checked adapters' names instead, one per line.
set -euo pipefail

usage="usage: sh/adapter-versions.sh [--list]"
if [[ $# -gt 1 || ($# -eq 1 && "$1" != --list) ]]; then
    echo "$usage" >&2
    exit 2
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."

adapters='.packages[]
| select((.name | startswith("rind-")) and (.publish == null or .publish == ["crates-io"]))'
if [[ "${1:-}" == --list ]]; then
    cargo metadata --no-deps --format-version 1 | jq -r "$adapters | .name"
    exit
fi

# shellcheck disable=SC2016 # A jq program, not a shell expansion.
program='
# The semver-breaking part of a version or caret requirement, or null when it
# names no such part.
def breaking:
    (ltrimstr("^") | split(".")) as $v
    | if ($v | any(test("^[0-9]+$") | not)) then null
      elif $v[0] != "0" then $v[0]
      elif ($v | length) >= 2 then "\($v[0]).\($v[1])"
      else null end;
def norm: gsub("-"; "_");

'"$adapters"'
| (.name | ltrimstr("rind-") | norm) as $upstream
| ([.dependencies[] | select(.kind == null and ((.rename // .name) | norm) == $upstream) | .req]) as $reqs
| (.metadata.rind.upstream // null) as $declared
| (if $declared != null then $declared elif ($reqs | length) == 1 then $reqs[0] else null end) as $req
| if $req == null then
    "\(.name): needs one dependency named \($upstream), or package.metadata.rind.upstream"
  elif ($req | breaking) == null then
    "\(.name): upstream requirement \($req) is not a caret requirement naming major.minor, or major from 1.0 on"
  elif (.version | breaking) != ($req | breaking) then
    "\(.name) \(.version): version must begin with \($req | breaking), the breaking part of \($upstream) \($req)"
  else empty end
'
# shellcheck disable=SC2016 # A jq program, not a shell expansion.
releases='
# A version'"'"'s numbers, without a pre-release or build part.
def numbers: sub("[-+].*"; "") | split(".") | map(tonumber);
(.packages | map({key: .name, value: .version}) | from_entries) as $versions
| ($notes | scan("package == \"([^\"]+)\" and version == \"([^\"]+)\"")) as [$name, $version]
| if $versions[$name] == null then
    ".release-plz.toml: a note names \($name), which is no crate here"
  elif ($version | numbers) < ($versions[$name] | numbers) then
    ".release-plz.toml: delete the note for \($name) \($version), which shipped before \($versions[$name])"
  else empty end
'
# shellcheck disable=SC2016 # A jq program, not a shell expansion.
replaced='
.packages[] | select(.publish == null or .publish == ["crates-io"]) | .name as $name | .dependencies[]
| select(.kind != "dev" and (.name | IN("aws-lc-rs", "aws-lc-sys", "aws-lc-fips-sys", "ring")))
| "\($name): depends on \(.name) outside its tests, which rind replaces"
'

metadata=$(cargo metadata --no-deps --format-version 1)
errors=$(
    jq -r "$program" <<<"$metadata" || exit 1
    jq -r --rawfile notes .release-plz.toml "$releases" <<<"$metadata" || exit 1
    jq -r "$replaced" <<<"$metadata"
)
if [[ -n "$errors" ]]; then
    echo "$errors" >&2
    exit 1
fi
