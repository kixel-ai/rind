#!/usr/bin/env bash
# Exercise sh/subshell.sh with a stub `nix`.
set -euo pipefail

root=$PWD
export RIND_NO_GATE=1

stubs=$(mktemp -d)
trap 'rm -rf "$stubs"' EXIT
mkdir "$stubs/bin"
# Only the stubs on PATH, so the host's own tools cannot leak in.
bash=$(command -v bash)
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '#!%s\nprintf "%%s\\n" nix "$@" "wrapper=${RUSTC_WORKSPACE_WRAPPER-unset}"\n' "$bash" >"$stubs/bin/nix"
chmod +x "$stubs/bin/nix"

actual=$(RUSTC_WORKSPACE_WRAPPER='' PATH="$stubs/bin" "$bash" "$root/sh/subshell.sh" msrv-1_91 -- cargo check 'a b' --)
expected=$(printf '%s\n' nix develop .#msrv-1_91 --command cargo check 'a b' -- 'wrapper=')
[ "$actual" = "$expected" ] || {
    printf 'sh/subshell.sh msrv-1_91 printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}

# Proof subshells wrap with a user systemd memory scope when available.
mkdir "$stubs/capped"
cp "$stubs/bin/nix" "$stubs/capped/"
# shellcheck disable=SC2016 # The stub expands these when it runs.
printf '#!%s\nprintf "%%s\\n" systemd-run "$@"\n' "$bash" >"$stubs/capped/systemd-run"
chmod +x "$stubs/capped/systemd-run"
# Provide uname and id in capped/ so PATH="$stubs/capped" stays self-contained.
ln -s "$(command -v uname)" "$stubs/capped/uname"
ln -s "$(command -v id)" "$stubs/capped/id"
: >"$stubs/fake-bus"
capped() {
    GITHUB_ACTIONS='' RIND_SUBSHELL_SCOPED='' \
        RIND_SUBSHELL_MEMORY_MAX='' RIND_SUBSHELL_MEMORY_HIGH='' RIND_SUBSHELL_SWAP_MAX='' \
        RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
        PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove "$@"
}
# Each run names its own unit, so match the varying suffix and then compare the rest exactly.
units=()
# `--changed` gets a full run's limits, since it can end by deciding every verdict.
# shellcheck disable=SC2086 # Split the arguments.
for args in lean 'lean --changed'; do
    actual=$(capped $args)
    [[ $actual =~ --unit=(rind-prove-[0-9]+-[0-9]+)$'\n' ]] || {
        printf 'sh/subshell.sh prove (capped) named no rind-prove-<pid>-<random> unit:\n%s\n' "$actual" >&2
        exit 1
    }
    unit=${BASH_REMATCH[1]}
    units+=("$unit")
    expected=$(printf '%s\n' systemd-run --user --quiet --scope "--unit=$unit" --slice=background.slice \
        -p MemoryHigh=24G -p MemoryMax=28G -p MemorySwapMax=4G -- \
        nix develop .#prove --command admin/prove $args)
    [ "$actual" = "$expected" ] || {
        printf 'sh/subshell.sh prove (capped) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
        exit 1
    }
done
[ "${units[0]}" != "${units[1]}" ] || {
    echo "sh/subshell.sh prove reused the unit name ${units[0]}" >&2
    exit 1
}
# Disabling the scope cap or running under CI passes through directly.
actual=$(GITHUB_ACTIONS=true RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
    PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean)
expected=$(printf '%s\n' nix develop .#prove --command admin/prove lean 'wrapper=')
[ "$actual" = "$expected" ] || {
    printf 'sh/subshell.sh prove (CI) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}
actual=$(GITHUB_ACTIONS='' RIND_SUBSHELL_MEMORY_MAX=0 \
    RIND_SYSTEMD_BUS="$stubs/fake-bus" RUSTC_WORKSPACE_WRAPPER='' \
    PATH="$stubs/capped" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean)
[ "$actual" = "$expected" ] || {
    printf 'sh/subshell.sh prove (disabled) printed:\n%s\nexpected:\n%s\n' "$actual" "$expected" >&2
    exit 1
}

# In a `quest gate` scope, sh/memory-cap.sh lowers each limit above the proof's and
# raises none, at once and after a daemon-reload applies the drop-ins in name order.
gate_scope() {
    local LC_ALL=C fake=$stubs/host when=$1 want="$5 $6 $7" property value dropin
    local scope=$fake/sys/fs/cgroup/quest-gate-1.scope overrides=$fake/quest-gate-1.scope.d
    local -A knob=([MemoryMax]=memory.max [MemoryHigh]=memory.high [MemorySwapMax]=memory.swap.max)
    apply() {
        while IFS='=' read -r property value; do
            if [ -n "$value" ]; then echo "$value" >"$scope/${knob[$property]}"; fi
        done
    }
    systemctl() {
        case $2 in
        show) echo "${overrides%.d}" ;;
        set-property)
            for property in "${@:5}"; do
                echo "$property" | tee "$overrides/50-${property%%=*}.conf" | apply
            done
            ;;
        esac
    }
    expect_limits() {
        local got
        got=$(cat "$scope"/memory.{max,high,swap.max} | numfmt --to-unit=Gi --invalid=ignore | xargs)
        [ "$got" = "$want" ] || {
            echo "sh/memory-cap.sh took a scope with $when to $got GiB $1, not $want" >&2
            exit 1
        }
    }
    rm -rf "$fake"
    mkdir -p "$fake/proc/self" "$scope" "$overrides"
    echo 0::/quest-gate-1.scope >"$fake/proc/self/cgroup"
    printf '%s\n' "MemoryMax=$2" "MemoryHigh=$3" "MemorySwapMax=$4" |
        numfmt --delimiter== --field=2 --from-unit=Gi --invalid=ignore |
        tee "$overrides/memory-guard.conf" | apply
    # shellcheck source=sh/memory-cap.sh
    source "$root/sh/memory-cap.sh"
    if [ -n "${light:-}" ]; then light_caps; fi
    cap_gate_scope "$fake"
    expect_limits "at once"
    for dropin in "$overrides"/*.conf; do apply <"$dropin"; done
    expect_limits "after a daemon-reload"
}
# A scope's memory.max, memory.high and memory.swap.max in GiB, then what they become.
while IFS='|' read -r when limits; do
    # shellcheck disable=SC2086 # Six words.
    (unset "${!RIND_SUBSHELL_@}" && gate_scope "$when" $limits)
done <<EOF
no limits|max max max 28 24 4
looser memory and tighter swap|113 110 2 28 24 2
tighter memory and looser swap|20 18 16 20 18 4
tighter memory and swap|20 18 2 20 18 2
EOF
# A light run's are half of those, or what the caller set where that is less.
(unset "${!RIND_SUBSHELL_@}" && light=1 gate_scope "a light run" max max max 14 12 2)
(unset "${!RIND_SUBSHELL_@}" && light=1 RIND_SUBSHELL_MEMORY_MAX=10G RIND_SUBSHELL_SWAP_MAX=0 gate_scope "a light run and caps" max max 3 10 12 3)

# A kernel without swap accounting still lets us lower the memory limits.
(
    unset "${!RIND_SUBSHELL_@}"
    gate_scope "no limits" max max max 28 24 4
    cd "$stubs/host"
    scope=$PWD/sys/fs/cgroup/quest-gate-1.scope
    rm "$scope/memory.swap.max"
    echo max >"$scope/memory.max"
    systemctl() {
        case $2 in
            show) echo "$PWD/test.scope" ;;
            set-property) printf '%s\n' "${@:5}" >applied ;;
        esac
    }
    cap_gate_scope "$PWD"
    [[ $(<applied) == "MemoryMax=$(numfmt --from=iec 28G)" ]]
    rm "$scope/memory.max"
    if cap_gate_scope "$PWD"; then exit 1; fi
    echo max >"$scope/memory.max"

    status=0
    mem_max=invalid cap_gate_scope "$PWD" 2>/dev/null || status=$?
    [[ $status == 2 ]]
    rm applied
    for mode in empty failed; do
        systemctl() {
            if [[ $2 == show ]]; then
                if [[ $mode == failed ]]; then echo "$PWD/fail.scope"; return 1; fi
            else
                touch applied
            fi
        }
        if cap_gate_scope "$PWD"; then exit 1; fi
        [[ ! -e .d && ! -e fail.scope.d && ! -e applied ]]
    done
)

for bad in "-s390x -- true" "ct-vartime" "ct-vartime cargo" "ct-vartime --" ".#x -- true" "-- true"; do
    # shellcheck disable=SC2086 # Split each case into its arguments.
    if PATH="$stubs/bin" "$bash" "$root/sh/subshell.sh" $bad 2>/dev/null; then
        echo "sh/subshell.sh accepted: $bad" >&2
        exit 1
    fi
done

# The snapshot's key hashes every path of the checkout that flake.nix names outside
# its comments. `self` would be the whole checkout.
flake_inputs=$(sed -n '/^flake_inputs=(/,/^)/p' sh/subshell.sh | sed '1d;$d;s/^ *//' | sort)
flake_code=$(sed 's/^ *#.*//' flake.nix)
named=$({
    printf '%s\n' flake.nix flake.lock
    grep -oE '\.\.?/[[:alnum:]_./-]+' <<<"$flake_code" | sed 's,^\./,,'
} | sort -u)
if [[ "$flake_inputs" != "$named" ]] || grep -nwE 'self' <<<"$flake_code" >&2; then
    printf 'sh/subshell.sh keys a shell by\n%s\nbut flake.nix reads\n%s\n' "$flake_inputs" "$named" >&2
    exit 1
fi

# A snapshot of a shell: `nix` is a stub that records each call and, as
# `print-dev-env`, links a profile into a store and prints an environment.
(
    unset GITHUB_ACTIONS RIND_SUBSHELL_NO_CACHE "${!RIND_SUBSHELL_@}"
    export LC_ALL=C XDG_CACHE_HOME=$stubs/cache CALLS=$stubs/calls STORE=$stubs/store BASH_PATH=$bash
    mkdir -p "$stubs/snapshot" "$stubs/flake" "$STORE"
    cat >"$stubs/snapshot/nix" <<'EOF'
#!/usr/bin/env bash
echo "$1" >>"$CALLS"
# The shell that stands in for a snapshot runs as long as its command, so it must
# not hold the lock.
if [[ "$1" == develop ]]; then
    if ls -l /proc/$$/fd 2>/dev/null | grep -qF "$XDG_CACHE_HOME"; then echo locked; else echo developed; fi
    exit 7
fi
[[ "$1 $2 $4" == 'print-dev-env --profile .#miri' ]] || exit 9
[[ -z "${FAIL:-}" ]] || exit 1
if [[ -n "${CHANGE:-}" ]]; then echo changed >>"$CHANGE"; fi
sleep "${DELAY:-0}"
store=$(mktemp -d "$STORE/env.XXXXXX")
ln -s "$store" "$3-1-link"
ln -s "${3##*/}-1-link" "$3"
printf '%s\n' "BASH='$BASH_PATH'" "export FROM_SHELL=\$((40 + 2))"
EOF
    chmod +x "$stubs/snapshot/nix"
    # shellcheck disable=SC2030 # Only these runs need the stub.
    PATH=$stubs/snapshot:$PATH
    cd "$stubs/flake"
    for input in $flake_inputs; do
        mkdir -p "$(dirname "$input")"
        echo "$input" >"$input"
    done
    shells=$XDG_CACHE_HOME/rind/dev-shells
    # Runs a command in the shell after `$1`, and wants the calls of `nix` in `$2`.
    expect_calls() {
        local when=$1 want=$2 got status=0 out="42|a b|c'd|$STORE/env"
        if [[ "$want" == *develop ]]; then out=developed; fi
        : >"$CALLS"
        # shellcheck disable=SC2016 # The command expands these.
        got=$(bash "$root/sh/subshell.sh" miri -- \
            bash -c 'echo "$FROM_SHELL|$1|$2|${NIX_GCROOT%.*}"; exit 7' x 'a b' "c'd") || status=$?
        [[ "$got|$status" == "$out|7" && "$(xargs <"$CALLS")" == "$want" ]] || {
            printf 'sh/subshell.sh after %s called nix for "%s", not "%s", exited %s and printed:\n%s\n' \
                "$when" "$(xargs <"$CALLS")" "$want" "$status" "$got" >&2
            exit 1
        }
    }
    expect_calls "nothing" print-dev-env
    expect_calls "a run" ""
    for input in $flake_inputs; do
        echo edit >>"$input"
        expect_calls "an edit to $input" print-dev-env
    done
    # Without its garbage collector root, the store may have lost the shell.
    rm -r "$STORE"/env.*
    expect_calls "a collected store" print-dev-env
    expect_calls "taking it again" ""
    rm "$shells"/miri-*.profile
    expect_calls "losing its root" print-dev-env
    RIND_SUBSHELL_NO_CACHE=1 expect_calls "RIND_SUBSHELL_NO_CACHE" develop
    GITHUB_ACTIONS=true expect_calls "CI" develop

    # A failed snapshot, or one that the flake changed under, leaves none.
    for failure in FAIL=1 CHANGE=flake.nix; do
        echo edit >>flake.nix
        export "${failure?}"
        expect_calls "$failure" "print-dev-env develop"
        unset FAIL CHANGE
        expect_calls "recovering from $failure" print-dev-env
    done

    # Runs that start together take one, and none of their commands holds the lock.
    echo edit >>flake.nix
    : >"$CALLS"
    for run in 1 2 3 4 5 6; do
        DELAY=1 bash "$root/sh/subshell.sh" miri -- bash -c 'echo "$FROM_SHELL"; ls -l /proc/$$/fd /dev/fd 2>/dev/null' >"$stubs/run$run" &
    done
    wait
    if [[ "$(cat "$stubs"/run? | grep -cx 42)" != 6 || "$(xargs <"$CALLS")" != print-dev-env ]] || grep -F "$shells" "$stubs"/run?; then
        echo "concurrent sh/subshell.sh runs called nix for \"$(xargs <"$CALLS")\" and printed:" >&2
        cat "$stubs"/run? >&2
        exit 1
    fi

    # Taking one drops those unused for 14 days. A run counts as a use.
    find "$shells" -name '*.env' -exec touch -d '15 days ago' {} +
    expect_calls "15 days" ""
    used=$(find "$shells" -name '*.env' -mtime -1)
    echo edit >>flake.nix
    expect_calls "another edit" print-dev-env
    left=("$shells"/*.env)
    [[ -e "$used" && ${#left[@]} == 2 && "$(find "$shells" -name '*.profile' | wc -l)" == 2 ]] || {
        printf 'sh/subshell.sh kept these snapshots:\n%s\n' "$(ls "$shells")" >&2
        exit 1
    }
)

# sh/export-dev-shell.sh hands a job's later steps what the shell changed: a
# value of several lines whole, PATH in order, and no directory that
# `nix develop` deletes as it exits.
mkdir "$stubs/export"
cat >"$stubs/export/nix" <<'EOF'
#!/usr/bin/env bash
[[ "$1 $2 $3" == 'develop .#miri --command' ]] || exit 9
shift 3
export ADDED=$'two\nlines' CHANGED=new TMPDIR=/gone NIX_BUILD_TOP=/gone PATH="/shim:/tools:$PATH"
exec "$@"
EOF
chmod +x "$stubs/export/nix"
: >"$stubs/env"
: >"$stubs/path"
export_shell() {
    # shellcheck disable=SC2031 # The snapshot runs' PATH is theirs alone.
    CHANGED=old KEPT=same GITHUB_ENV=$stubs/env GITHUB_PATH=$stubs/path PATH="$stubs/export:$PATH" \
        "$bash" "$root/sh/export-dev-shell.sh" "$1"
}
export_shell miri
actual=$(sed -E 's/rind-dev-shell-[0-9]+/END/' "$stubs/env")
for want in $'ADDED<<END\ntwo\nlines\nEND' $'CHANGED<<END\nnew\nEND'; do
    [[ "$actual" == *"$want"* ]] || {
        printf 'sh/export-dev-shell.sh wrote:\n%s\nwithout:\n%s\n' "$actual" "$want" >&2
        exit 1
    }
done
if grep -E '^(KEPT|TMPDIR|NIX_BUILD_TOP|PATH|PWD|SHLVL)<<' "$stubs/env" >&2; then
    echo "sh/export-dev-shell.sh exported a variable it should leave out" >&2
    exit 1
fi
[[ "$(tail -n 3 "$stubs/path")" == "$stubs/export"$'\n/tools\n/shim' ]] || {
    printf 'sh/export-dev-shell.sh wrote PATH out of order:\n%s\n' "$(cat "$stubs/path")" >&2
    exit 1
}
# A shell that fails to build fails the step.
if export_shell broken; then
    echo "sh/export-dev-shell.sh passed though nix develop failed" >&2
    exit 1
fi
