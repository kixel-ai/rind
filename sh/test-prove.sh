#!/usr/bin/env bash
# Check which dev shell sh/prove.sh picks, with a stub `quest`.
set -euo pipefail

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
