#!/usr/bin/env bash
# The workspace crates whose `[package.metadata.rind] role` is one of ROLEs,
# by default `core` and `adapter`: rind and its adapters, the crates published
# to crates.io, which the backend-specific runs (sh/portable.sh, sh/armv7.sh,
# sh/qemu.sh, admin/coverage, build.yml) test. `--except NAME` leaves one out.
#
# Usage: sh/crates.sh [--except NAME]... [ROLE...] [-- COMMAND [ARG...]]
#
# With a COMMAND, it runs COMMAND ARG... followed by `-p NAME` for each crate.
# Without one, it prints those `-p NAME` arguments on one line, which a script
# keeps the failure of by assigning first:
#   list=$(sh/crates.sh); read -ra packages <<<"$list"
#
# The roles are `core` (rind), `adapter` (a published crate that implements
# another crate's API on rind), `binding` (rind-python, published to PyPI),
# and `internal` (unpublished tools, tests, and benchmarks). It fails if a
# member names no role, or if a crate's role disagrees with whether its
# manifest publishes it, so a new crate cannot drop out of these lists.
set -euo pipefail

except=()
roles=()
while [[ $# -gt 0 ]]; do
    case $1 in
        --except)
            except+=("$2")
            shift 2
            ;;
        --)
            shift
            break
            ;;
        *)
            roles+=("$1")
            shift
            ;;
    esac
done
[[ ${#roles[@]} -gt 0 ]] || roles=(core adapter)

root=$(dirname "${BASH_SOURCE[0]}")/..
list=$(cargo metadata --format-version 1 --no-deps --locked --manifest-path "$root/Cargo.toml" | jq -er \
    --arg roles "${roles[*]}" --arg except "${except[*]:-}" '
    .packages as $packages
    | ($packages | map(select(.metadata.rind.role == null) | .name)) as $missing
    | if $missing != [] then
        error("no [package.metadata.rind] role in: \($missing | join(", "))")
      else . end
    | ($packages
        | map(select(.metadata.rind.role as $role
            | (["core", "adapter"] | index($role) != null) != (.publish == null))
          | .name)) as $odd
    | if $odd != [] then
        error("role disagrees with publish (core and adapter crates, and only they, publish): \($odd | join(", "))")
      else . end
    | ($roles | split(" ")) as $roles
    | ($except | split(" ")) as $except
    | [$packages[]
        | select(.metadata.rind.role as $role | $roles | index($role) != null)
        | select(.name as $name | $except | index($name) == null)
        | .name]
    | if . == [] then error("no crate has role \($roles | join(" or "))") else . end
    | sort | map("-p " + .) | join(" ")')

if [[ $# -eq 0 ]]; then
    echo "$list"
else
    read -ra packages <<<"$list"
    exec "$@" "${packages[@]}"
fi
