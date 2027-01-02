#!/usr/bin/env bash
# Exercise the gates that sh/ci.sh and sh/dispatch.sh enter by themselves, and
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
        [[ "$*" == "gate -- env QUEST_GATE_ADMITTED=1 "* ]] || exit 91
        exit 0
        ;;
    test)
        [[ " $* " != *" --json "* ]] || printf '%s\n' '{"include":[{"task":"shell","tier":"pr"}]}'
        ;;
esac
EOF
chmod +x "$tmp/quest/quest"
QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" "$root/sh/ci.sh" --all
[[ "$(cat "$tmp/quest.calls")" == gate* ]] || {
    echo "sh/ci.sh did not auto-gate" >&2
    exit 1
}
rm "$tmp/quest.calls"
RIND_NO_GATE=1 QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" "$root/sh/ci.sh" --all >/dev/null
rm "$tmp/quest.calls"
QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" "$root/sh/ci.sh" --all --query >/dev/null
if [[ -e "$tmp/quest.calls" ]] && [[ "$(head -n 1 "$tmp/quest.calls")" == gate* ]]; then
    echo "sh/ci.sh --query unexpectedly auto-gated" >&2
    exit 1
fi
rm -f "$tmp/quest.calls"
for admitted in QUEST_GATE_ADMITTED QUEST_GATE_LEASE; do
    env "$admitted=1" QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" "$root/sh/ci.sh" --all
    [[ "$(cat "$tmp/quest.calls")" != gate* ]] || {
        echo "$admitted did not suppress the CI gate" >&2
        exit 1
    }
    rm "$tmp/quest.calls"
done
set +e
QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" ALLOW_HOST_TOOLCHAIN=1 \
    "$root/sh/dispatch.sh" task no-such >/dev/null 2>&1
status=$?
set -e
assert_status 2 "$status" 'dispatch task no-such'
[[ ! -e "$tmp/quest.calls" ]] || {
    echo "dispatch task unexpectedly auto-gated" >&2
    exit 1
}
for action in check fix; do
    QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" ALLOW_HOST_TOOLCHAIN=1 CHECK_MODULES=bogus \
        "$root/sh/dispatch.sh" "$action" --all >/dev/null 2>&1 || true
    [[ -e "$tmp/quest.calls" && "$(head -n 1 "$tmp/quest.calls")" == gate* ]] || {
        echo "dispatch $action did not auto-gate" >&2
        exit 1
    }
    rm "$tmp/quest.calls"
done
for admitted in QUEST_GATE_ADMITTED QUEST_GATE_LEASE; do
    set +e
    env "$admitted=1" CHECK_MODULES=bogus ALLOW_HOST_TOOLCHAIN=1 QUEST_CALLS="$tmp/quest.calls" PATH="$tmp/quest:$PATH" \
        "$root/sh/dispatch.sh" check --all >/dev/null 2>&1
    status=$?
    set -e
    assert_status 2 "$status" 'dispatch check with an invalid module'
    if [[ -e "$tmp/quest.calls" ]] && [[ "$(head -n 1 "$tmp/quest.calls")" == gate* ]]; then
        echo "$admitted did not suppress the dispatch gate" >&2
        exit 1
    fi
done

echo 'test-guards: passed'
