#!/usr/bin/env bash
# Exercise the gates that sh/{ci,dispatch,prove}.sh enter by themselves, and
# keep sh/ci.sh to the Bash 3.2 that macOS ships.
set -euo pipefail

root=$(git rev-parse --show-toplevel)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

assert_status() {
    local want=$1 got=$2 what=$3
    [[ "$got" == "$want" ]] || {
        printf '%s exited %s, expected %s\n' "$what" "$got" "$want" >&2
        exit 1
    }
}

# Indexed arrays and string loops are the Bash 3.2 subset used by sh/ci.sh.
if grep -Eq 'declare -A|\[\[ -v ' "$root/sh/ci.sh"; then
    echo "sh/ci.sh still uses a Bash 4-only skip-list construct" >&2
    exit 1
fi

# A gate stub records admission and stops before the real command. Querying and
# task dispatch must bypass it, while a normal local CI run must enter it.
unset QUEST_GATE_ADMITTED QUEST_GATE_LEASE RIND_NO_GATE GITHUB_ACTIONS CHECK_QUEUE
mkdir "$tmp/quest"
cat >"$tmp/quest/quest" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$QUEST_CALLS"
case "$1" in
    gate)
        [[ "$*" == "gate -- env QUEST_GATE_ADMITTED=1 "* || "$*" == "gate --timeout "*" -- admin/prove "* ]] || exit 91
        exit 0
        ;;
    changed) git rev-parse HEAD ;;
    test)
        [[ " $* " != *" --json "* ]] || printf '%s\n' '{"include":[{"task":"shell","tier":"pr"}]}'
        ;;
esac
EOF
chmod +x "$tmp/quest/quest"
# Whether a script, run with the stub and these variables, entered the gate.
# Its output and exit status are in $tmp/out and $status.
status=0
gated() {
    status=0
    : >"$tmp/quest.calls"
    env QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" "$@" >"$tmp/out" 2>&1 || status=$?
    [[ "$(head -n 1 "$tmp/quest.calls")" == gate* ]]
}
enters() {
    gated "$@" || {
        echo "did not enter the gate: $*" >&2
        exit 1
    }
    assert_status 0 "$status" "the gate of $*"
}
bypasses() {
    if gated "$@"; then
        echo "entered the gate: $*" >&2
        exit 1
    fi
}

ci=$root/sh/ci.sh
enters "$ci" --all
bypasses RIND_NO_GATE=1 "$ci" --all
assert_status 0 "$status" 'sh/ci.sh with RIND_NO_GATE=1'
# A query needs no slot, whether or not it names a base.
for base in "" HEAD --all; do
    bypasses "$ci" ${base:+"$base"} --query
    assert_status 0 "$status" "sh/ci.sh $base --query"
    grep -q shell "$tmp/out" || {
        echo "sh/ci.sh $base --query printed no task" >&2
        exit 1
    }
done

# check and fix enter it too, with a module that does not exist to stop them
# right after. A task never does.
dispatch=(ALLOW_HOST_TOOLCHAIN=1 CHECK_MODULES=bogus "$root/sh/dispatch.sh")
bypasses "${dispatch[@]}" task no-such
assert_status 2 "$status" 'dispatch task no-such'
for action in check fix; do
    enters "${dispatch[@]}" "$action" --all
    bypasses RIND_NO_GATE=1 "${dispatch[@]}" "$action" --all
    assert_status 2 "$status" "dispatch $action with an invalid module"
    # Outside the dev shell they fail at once, and wait for no slot.
    bypasses IN_RIND_DEV_SHELL= ALLOW_HOST_TOOLCHAIN= "$root/sh/dispatch.sh" "$action" --all
    assert_status 1 "$status" "dispatch $action outside the dev shell"
    [[ ! -s "$tmp/quest.calls" ]] || {
        echo "dispatch $action called quest outside the dev shell" >&2
        exit 1
    }
done

# Only QUEST_GATE_ADMITTED=1, or a lease of any name, says that a gate admitted
# the command. sh/prove.sh refuses to run in one, and starts its own otherwise.
# admin/bench-report-test checks `collect` for the same.
for admitted in "" 0 1; do
    for lease in "" 0 cmd-1; do
        vars=(QUEST_GATE_ADMITTED="$admitted" QUEST_GATE_LEASE="$lease")
        prove=("${vars[@]}" RIND_PROVE_NO_PREFLIGHT=1 bash "$root/sh/prove.sh" lean)
        if [[ "$admitted" == 1 || -n "$lease" ]]; then
            bypasses "${vars[@]}" "$ci" --all
            assert_status 0 "$status" 'sh/ci.sh in a gate'
            bypasses "${vars[@]}" "${dispatch[@]}" check --all
            assert_status 2 "$status" 'dispatch check with an invalid module'
            bypasses "${prove[@]}"
            assert_status 2 "$status" 'sh/prove.sh in a gate'
        else
            enters "${vars[@]}" "$ci" --all
            enters "${vars[@]}" "${dispatch[@]}" check --all
            enters "${prove[@]}"
        fi
    done
done

echo 'test-guards: passed'
