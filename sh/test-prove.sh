#!/usr/bin/env bash
# Check which dev shell sh/prove.sh picks, with a stub `quest`.
set -euo pipefail

# In a Git hook these name the repository that runs it, which `git init` would
# then change, whatever directory it is given.
locals=$(git rev-parse --local-env-vars)
# shellcheck disable=SC2086 # One name a line.
unset $locals

stubs=$(mktemp -d)
trap 'rm -rf "$stubs"' EXIT
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '#!%s\nprintf "%%s\\n" "$@"\n' "$(command -v bash)" >"$stubs/quest"
chmod +x "$stubs/quest"

# expect <shell> [admin/prove args...]
expect() {
    local shell=$1 actual expected
    shift
    actual=$(QUEST_GATE_ADMITTED='' QUEST_GATE_LEASE='' RIND_PROVE_NO_PREFLIGHT=1 PATH="$stubs:$PATH" bash sh/prove.sh "$@")
    expected=$(printf '%s\n' gate --timeout 12h sh/subshell.sh "$shell" -- admin/prove "$@")
    [[ $actual == "$expected" ]] || {
        printf 'sh/prove.sh %s ran:\n%s\nexpected:\n%s\n' "$*" "$actual" "$expected" >&2
        exit 1
    }
}

for flags in "" --fast --no-verdict-cache "--no-verdict-cache --fast" \
    "--verdict-dir dir" "--verdict-dir dir --fast" "--verdict-dir=dir" "--verdict-dir=dir --fast"; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    {
        expect vg $flags vg
        expect vg $flags vg --update-inventory
        expect prove $flags lean
        expect prove $flags bytes
        expect prove $flags
    }
done
# Only the subcommand counts, not an option's value or a later argument.
expect prove --verdict-dir vg lean
expect prove lean vg
# admin/prove refuses these itself.
expect prove --verdict-dir
expect prove --verdict-dir= vg

# `lean --changed` stops before the gate only where nothing is affected. The stub
# answers for admin/lean-modules and passes the other preflight checks.
tree=$stubs/tree
mkdir -p "$tree/sh" "$tree/admin"
cp sh/prove.sh "$tree/sh"
git -C "$tree" init -q
printf '#!%s\n' "$(command -v bash)" | tee "$tree/admin/proof-quotes" >"$stubs/python3"
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '%s\n' '[[ "${2:-}" == --changed ]] || exit 0' '[[ -z ${GIT_DIR:-} ]] || exit 9' \
    'echo "$3" >"$ASKED"' 'printf "%b" "$AFFECTED"' 'exit "$STATUS"' >>"$stubs/python3"
chmod +x "$stubs/python3" "$tree/admin/proof-quotes"

# changed <gate|stop|fail> <base asked, or nothing> <lean-modules' output> <its status> [args...]
changed() {
    local want=$1 base=$2 affected=$3 status=$4 actual code=0
    shift 4
    rm -f "$stubs/asked"
    actual=$(cd "$tree" && QUEST_GATE_ADMITTED='' QUEST_GATE_LEASE='' RIND_PROVE_NO_PREFLIGHT='' GIT_DIR="$tree/.git" \
        ASKED="$stubs/asked" AFFECTED="$affected" STATUS="$status" PATH="$stubs:$PATH" bash sh/prove.sh "$@" 2>&1) || code=$?
    case $want:$code:$actual in
        gate:0:gate$'\n'*) ;;
        stop:0:"admin/prove: no Lean modules affected since $base"*) ;;
        fail:"$status":) ;;
        *) printf 'sh/prove.sh %s: wanted %s, exited %s and printed:\n%s\n' "$*" "$want" "$code" "$actual" >&2; exit 1 ;;
    esac
    [[ $(cat "$stubs/asked" 2>/dev/null) == "$base" ]] || { echo "sh/prove.sh $* compared with another base than $base" >&2; exit 1; }
    if [[ $want == stop && $affected == left* && $actual != *"left to main's nightly run: a step"* ]]; then
        echo "sh/prove.sh $* dropped what the nightly run checks" >&2
        exit 1
    fi
}
changed stop origin/main "" 0 lean --changed
changed stop HEAD "left a step\n" 0 lean --changed HEAD
changed stop HEAD "" 0 --verdict-dir dir lean --changed=HEAD
for line in "module Rind.Der.Spec" "check apple" "build Rind.Der.Spec" "policy admin/ledger" "refresh a.b" "unknown" "left"; do
    changed gate HEAD "left a step\n$line\n" 0 lean --changed HEAD
done
# Not knowing is no pass, whatever it printed first.
changed fail HEAD "" 2 lean --changed HEAD
changed fail HEAD "left a step\n" 1 lean --changed HEAD
# These compare nothing, or admin/prove refuses them.
for arguments in "lean" "lean Rind.Der.Spec" "lean --reuse-key" "lean --changed=" "lean --changed -x" "lean --changed HEAD more" "vg --changed" "--fast lean --changed" ""; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    changed gate "" "" 0 $arguments
done
