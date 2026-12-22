# shellcheck shell=bash disable=SC2034 # Sourced: the callers read these.
# The memory one local proof run may use, for `sh/subshell.sh`'s scope and
# `admin/prove`'s Lean slots: `RIND_SUBSHELL_MEMORY_HIGH`, where the kernel
# starts to throttle it, `RIND_SUBSHELL_MEMORY_MAX` (`0` disables the cap), and
# `RIND_SUBSHELL_SWAP_MAX`.
mem_high=${RIND_SUBSHELL_MEMORY_HIGH:-32G}
mem_max=${RIND_SUBSHELL_MEMORY_MAX:-40G}
swap_max=${RIND_SUBSHELL_SWAP_MAX:-8G}

# Caps the `quest gate` scope this shell runs in, unless it has a cap, and fails
# outside one. A proof moved to a scope of its own would outlive the gate's
# deadline and keep its Lean slot.
cap_gate_scope() {
    local hierarchy cgroup unit
    [[ $mem_max != 0 && -r /proc/self/cgroup ]] && command -v systemctl >/dev/null 2>&1 || return 1
    IFS=: read -r hierarchy _ cgroup </proc/self/cgroup
    unit=${cgroup##*/}
    [[ $hierarchy == 0 && $unit == quest-gate-*.scope ]] || return 1
    [[ $(<"/sys/fs/cgroup$cgroup/memory.max") == max ]] || return 0
    local -a limits=("MemoryMax=$mem_max")
    [[ $mem_high == 0 ]] || limits+=("MemoryHigh=$mem_high")
    [[ $swap_max == 0 ]] || limits+=("MemorySwapMax=$swap_max")
    systemctl --user set-property --runtime "$unit" "${limits[@]}"
}
