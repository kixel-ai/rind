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

# A caller tells stale verdicts (65) and a partial run (69) from a failed proof (1),
# with the scope and without.
mkdir "$stubs/status"
ln -s "$stubs/capped/uname" "$stubs/capped/id" "$stubs/status/"
# shellcheck disable=SC2016 # The stubs expand these when they run.
{
    printf '#!%s\nexit "$STATUS"\n' "$bash" >"$stubs/status/nix"
    printf '#!%s\necho >"$SCOPED"\nwhile [ "$1" != -- ]; do shift; done\nshift\nexec "$@"\n' "$bash" >"$stubs/status/systemd-run"
}
chmod +x "$stubs/status/nix" "$stubs/status/systemd-run"
for want in 0 1 2 65 69 143; do
    for ci in '' true; do
        status=0
        rm -f "$stubs/scoped"
        STATUS=$want SCOPED=$stubs/scoped GITHUB_ACTIONS=$ci RIND_SUBSHELL_SCOPED='' \
            RIND_SUBSHELL_MEMORY_MAX='' RIND_SUBSHELL_MEMORY_HIGH='' RIND_SUBSHELL_SWAP_MAX='' \
            RIND_SYSTEMD_BUS="$stubs/fake-bus" \
            PATH="$stubs/status" "$bash" "$root/sh/subshell.sh" prove -- admin/prove lean || status=$?
        [ "$status" = "$want" ] || {
            echo "sh/subshell.sh prove exited $status where admin/prove exited $want" >&2
            exit 1
        }
        # Only outside CI does it run in a scope.
        if [ -n "$ci" ]; then [ ! -e "$stubs/scoped" ]; else [ -e "$stubs/scoped" ]; fi || {
            echo "sh/subshell.sh prove took the wrong path with GITHUB_ACTIONS='$ci'" >&2
            exit 1
        }
    done
done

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
