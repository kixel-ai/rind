#!/usr/bin/env bash
# Run a command in one of flake.nix's named dev shells, from the workspace root:
# `sh/subshell.sh <subshell> -- <command> [args...]`.
#
# Proof shells (`prove`, `hol-light`, `vg`) default to bounded memory outside
# CI on Linux with a reachable `systemd-run --user`, capped as sh/memory-cap.sh
# says in the `quest gate` scope they run in or else a transient
# `background.slice` one, so one runaway proof cannot starve sibling builds on a
# shared host.
#
# Outside CI, the shell's environment comes from a snapshot of an earlier run
# where one is current, as `saved_env` says, and from `nix develop` otherwise or
# with `RIND_SUBSHELL_NO_CACHE=1`.
set -euo pipefail

if [ $# -lt 3 ] || [ "$2" != -- ] || [[ ! $1 =~ ^[A-Za-z0-9][A-Za-z0-9_-]*$ ]]; then
    echo "usage: sh/subshell.sh <subshell> -- <command> [args...]" >&2
    exit 2
fi
subshell=$1
shift 2

# Every file that decides a shell: flake.nix, its lock, and what it reads, which
# sh/test-subshell.sh holds this to.
flake_inputs=(
    flake.nix
    flake.lock
    Cargo.lock
    Cargo.toml
    admin/binsec-alias.patch
    admin/ct-qemu-plugin.c
    admin/lake-cache-sync
    site/package.json
)

env_key() {
    { printf '%s\n' "$subshell" "$(uname -sm)" && sha256sum -- "${flake_inputs[@]}"; } | sha256sum
}

saved() { [[ -s $snapshot.env && -e $snapshot.profile ]]; }

# Takes the snapshot, under its lock, and drops what has gone unused.
take_snapshot() {
    local dir=$1 key=$2 fresh old
    rm -f "$snapshot.env" "$snapshot".profile*
    fresh=$(mktemp "$snapshot.tmp.XXXXXX") || return 1
    # Not if the flake changed under it.
    if ! nix print-dev-env --profile "$snapshot.profile" ".#$subshell" >"$fresh" ||
        [[ $(env_key) != "$key" ]]; then
        rm -f "$fresh" "$snapshot".profile*
        return 1
    fi
    mv "$fresh" "$snapshot.env" || return 1
    while IFS= read -r old; do
        rm -f "$old" "${old%.env}.lock" "${old%.env}".profile*
    done < <(find "$dir" -maxdepth 1 -name '*.env' -mtime +14)
    find "$dir" -maxdepth 1 -name '*.tmp.*' -mtime +1 -exec rm -f {} +
}

# Sets `snapshot` to the path, less its suffix, of what `nix print-dev-env` gives
# for the shell, taking it first if there is none for the current flake, and
# fails where there can be none. Sourcing `.env` does all that `nix develop`
# does, each shell's hook included. `.profile` is a garbage collector root, which
# keeps every store path that `.env` names, so a snapshot without one is taken
# again. One unused for 14 days goes, with its root.
saved_env() {
    local tool dir key
    [[ ${GITHUB_ACTIONS:-} != true && ${RIND_SUBSHELL_NO_CACHE:-} != 1 && -n ${XDG_CACHE_HOME:-${HOME:-}} ]] || return 1
    for tool in find flock mkdir mktemp mv readlink rm sha256sum touch uname; do
        command -v "$tool" >/dev/null 2>&1 || return 1
    done
    dir=${XDG_CACHE_HOME:-$HOME/.cache}/rind/dev-shells
    key=$(env_key) || return 1
    snapshot=$dir/$subshell-${key%% *}
    if ! saved; then
        mkdir -p "$dir" || return 1
        # Another run may have taken it during the wait. The lock goes with the
        # parentheses, so the command, `nix develop` included, does not hold it.
        # A fixed descriptor, since macOS's Bash 3.2 cannot pick one.
        (flock 9 && { saved || take_snapshot "$dir" "$key"; }) 9>"$snapshot.lock" || return 1
    fi
    touch "$snapshot.env"
}

cmd=(nix develop ".#$subshell" --command "$@")
if saved_env; then
    # The shell's own bash, as `nix develop` runs, which also sets NIX_GCROOT: the
    # collector keeps what a running process's environment names.
    while IFS= read -r line; do
        if [[ $line == "BASH='"*"'" ]]; then
            shell_bash=${line#"BASH='"}
            # shellcheck disable=SC2016 # The shell's bash expands these.
            cmd=("${shell_bash%\'}" --noprofile --norc -c '. "$0.env"; export NIX_GCROOT=$1; shift; exec "$@"'
                "$snapshot" "$(readlink -f "$snapshot.profile")" "$@")
            break
        fi
    done <"$snapshot.env"
fi

case $subshell in
prove | hol-light | vg)
    if [[ ${GITHUB_ACTIONS:-} != true ]]; then
        # shellcheck source=sh/memory-cap.sh
        source "${BASH_SOURCE[0]%/*}/memory-cap.sh"
        bus=${RIND_SYSTEMD_BUS:-${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/bus}
        if [[ $mem_max != 0 && -z ${RIND_SUBSHELL_SCOPED:-} ]] &&
            [[ $(uname -s) == Linux || -n ${RIND_SYSTEMD_BUS:-} ]] &&
            [[ -e $bus ]] && command -v systemd-run >/dev/null 2>&1; then
            export RIND_SUBSHELL_SCOPED=1
            # Ensure systemd-run --user can reach the bus even when XDG_RUNTIME_DIR is unset.
            if [[ -z ${DBUS_SESSION_BUS_ADDRESS:-} && -z ${XDG_RUNTIME_DIR:-} ]]; then
                export DBUS_SESSION_BUS_ADDRESS="unix:path=$bus"
            fi
            if ! cap_gate_scope; then
                # Name the unit so host reports and OOM logs attribute it to rind. systemd
                # refuses a name still loaded, which a reused PID alone could repeat.
                scope=(systemd-run --user --quiet --scope --unit="rind-$subshell-$$-$RANDOM" --slice=background.slice)
                [[ $mem_high == 0 ]] || scope+=(-p "MemoryHigh=$mem_high")
                scope+=(-p "MemoryMax=$mem_max")
                [[ $swap_max == 0 ]] || scope+=(-p "MemorySwapMax=$swap_max")
                cmd=("${scope[@]}" -- "${cmd[@]}")
            fi
        fi
    fi
    ;;
esac

exec "${cmd[@]}"
