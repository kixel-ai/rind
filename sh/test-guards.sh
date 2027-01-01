#!/usr/bin/env bash
# Exercise the dev-shell command guards and the host admission gates.
set -euo pipefail

root=$(git rev-parse --show-toplevel)
unset GITHUB_ACTIONS RIND_ALLOW_CARGO_TEST RIND_ALLOW_LAKE_BUILD RIND_IN_PROVE
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

assert_status() {
    local want=$1 got=$2 what=$3
    [[ "$got" == "$want" ]] || {
        printf '%s exited %s, expected %s\n' "$what" "$got" "$want" >&2
        exit 1
    }
}

run_rejected() {
    local output status
    set +e
    output=$(PATH="$PATH" "$@" 2>&1)
    status=$?
    set -e
    printf '%s\n' "$output"
    assert_status 2 "$status" "$*"
}

# The default and prove shells both put this wrapper first. A stub behind it
# proves that the wrapper removes only its own directory before delegation.
cargo_guard=$(command -v cargo)
[[ "$cargo_guard" == */cargo && "$cargo_guard" == */nix/store/* ]] || {
    echo "cargo is not the dev-shell guard: $cargo_guard" >&2
    exit 1
}
mkdir "$tmp/bin"
cat >"$tmp/bin/cargo" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$GUARD_RECORD"
printf '%s\n' "$PATH" >>"${GUARD_PATH_RECORD:-/dev/null}"
EOF
chmod +x "$tmp/bin/cargo"
guard_path=$PATH
guard_dir=${cargo_guard%/*}
guard_after=${guard_path#*"$guard_dir:"}
run_cargo() { GUARD_RECORD="$tmp/cargo.calls" PATH="$guard_dir:$tmp/bin:$guard_after" "$cargo_guard" "$@"; }

rejected=$(run_rejected "$cargo_guard" test -p rind)
[[ "$rejected" == *"just test <family>"* && "$rejected" == *"cargo nextest run --cargo-profile test-fast"* ]] || {
    echo "cargo-guard guidance was incomplete: $rejected" >&2
    exit 1
}
run_rejected "$cargo_guard" t -p rind >/dev/null
run_rejected "$cargo_guard" --locked t -p rind >/dev/null
run_rejected "$cargo_guard" --frozen -vv test -p rind >/dev/null
run_rejected "$cargo_guard" -C . --color never test -p rind >/dev/null
: >"$tmp/cargo.calls"
run_cargo test --doc -p rind
run_cargo tree
run_cargo --locked test --no-run -p rind
# A release wrapper can be ahead of the guard while invoking the guard by
# absolute path. The guard must skip that earlier wrapper when it delegates.
mkdir "$tmp/after"
cat >"$tmp/after/cargo" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$GUARD_RECORD"
printf '%s\n' "$PATH" >>"${GUARD_PATH_RECORD:-/dev/null}"
EOF
chmod +x "$tmp/after/cargo"
mkdir "$tmp/ahead"
cat >"$tmp/ahead/cargo" <<EOF
#!/usr/bin/env bash
exec "$cargo_guard" "\$@"
EOF
chmod +x "$tmp/ahead/cargo"
: >"$tmp/cargo.calls"
GUARD_RECORD="$tmp/cargo.calls" PATH="$tmp/ahead:${cargo_guard%/*}:$tmp/after:$guard_after" \
    timeout 5 "$tmp/ahead/cargo" metadata
[[ "$(cat "$tmp/cargo.calls")" == metadata ]] || {
    echo "cargo-guard looped into a wrapper ahead of its directory" >&2
    exit 1
}
: >"$tmp/cargo.calls"
GUARD_RECORD="$tmp/cargo.calls" PATH="${cargo_guard%/*}:${cargo_guard%/*}:$tmp/after:$guard_after" \
    "$cargo_guard" metadata
[[ "$(cat "$tmp/cargo.calls")" == metadata ]] || {
    echo "cargo-guard did not remove duplicate guard directories" >&2
    exit 1
}
mkdir "$tmp/pre"
: >"$tmp/cargo.path"
GUARD_RECORD="$tmp/cargo.calls" GUARD_PATH_RECORD="$tmp/cargo.path" \
    PATH="$tmp/pre:${cargo_guard%/*}:$tmp/after:$guard_after" "$cargo_guard" metadata
[[ "$(cat "$tmp/cargo.path")" == *"$tmp/pre:"* ]] || {
    echo "cargo-guard dropped a prepended non-cargo shim directory" >&2
    exit 1
}
run_cargo --locked test --no-run -p rind
run_cargo +stable -q test --list -p rind
run_cargo nextest run --cargo-profile test-fast
RIND_ALLOW_CARGO_TEST=1 run_cargo test -p rind
GITHUB_ACTIONS=true run_cargo test -p rind
[[ "$(cat "$tmp/cargo.calls")" == *"test -p rind"* ]] || {
    echo "cargo-guard did not delegate to the next cargo" >&2
    exit 1
}

lake_guard=$(command -v lake)
[[ "$lake_guard" == */lake && "$lake_guard" == */nix/store/* ]] || {
    echo "lake is not the prove-shell guard: $lake_guard" >&2
    exit 1
}
cat >"$tmp/bin/lake" <<'EOF'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$GUARD_RECORD"
printf '%s\n' "$PATH" >>"${GUARD_PATH_RECORD:-/dev/null}"
EOF
chmod +x "$tmp/bin/lake"
lake_dir=${lake_guard%/*}
lake_after=${guard_path#*"$lake_dir:"}
run_lake() { GUARD_RECORD="$tmp/lake.calls" PATH="$lake_dir:$tmp/bin:$lake_after" "$lake_guard" "$@"; }

rejected=$(run_rejected "$lake_guard" build Rind.Foo)
[[ "$rejected" == *"just prove lean <Module>"* ]] || {
    echo "lake-guard guidance was incomplete: $rejected" >&2
    exit 1
}
: >"$tmp/lake.calls"
run_lake -d proofs build --no-build Rind.Foo
RIND_IN_PROVE=1 run_lake build Rind.Foo
RIND_ALLOW_LAKE_BUILD=1 run_lake build Rind.Foo
GITHUB_ACTIONS=true run_lake build Rind.Foo
run_lake build --help
[[ "$(cat "$tmp/lake.calls")" == *"build Rind.Foo"* ]] || {
    echo "lake-guard did not delegate to the next lake" >&2
    exit 1
}
: >"$tmp/lake.path"
GUARD_RECORD="$tmp/lake.calls" GUARD_PATH_RECORD="$tmp/lake.path" \
    PATH="$tmp/pre:${lake_guard%/*}:$tmp/bin:$lake_after" "$lake_guard" query
[[ "$(cat "$tmp/lake.path")" == *"$tmp/pre:"* ]] || {
    echo "lake-guard dropped a prepended non-lake shim directory" >&2
    exit 1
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
