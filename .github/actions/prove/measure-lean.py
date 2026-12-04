"""Log runner memory and disk while a Lean phase is running."""

import os
import subprocess
import sys


def sample():
    with open("/proc/meminfo") as meminfo:
        memory = {key.rstrip(":"): int(value) for key, value, *_ in map(str.split, meminfo)}
    with open("/proc/vmstat") as vmstat:
        oom_kills = dict(map(str.split, vmstat))["oom_kill"]
    processes = subprocess.check_output(
        ["ps", "-e", "-o", "rss=,comm=", "--sort=-rss"], text=True
    ).splitlines()
    lean_workers = sum(line.split(maxsplit=1)[1] == "lean" for line in processes)
    available = {"RAM": memory["MemAvailable"] // 1024}
    used = {"RAM": (memory["MemTotal"] - memory["MemAvailable"]) // 1024}
    for path in disks:
        fs = os.statvfs(path)
        available[path] = fs.f_bavail * fs.f_frsize // (1024 * 1024)
        used[path] = (fs.f_blocks - fs.f_bfree) * fs.f_frsize // (1024 * 1024)
    free = ", ".join(f"{name} {mib} MiB" for name, mib in available.items())
    occupied = ", ".join(f"{name} {mib} MiB" for name, mib in used.items())
    print(
        f"Lean runner available: {free}; used: {occupied}; "
        f"largest RSS (KiB): {processes[0].strip()}; Lean processes: {lean_workers}; "
        f"OOM kills: {oom_kills}",
        file=sys.stderr,
        flush=True,
    )
    return available, used


# Nix and the checkout may share a filesystem. Measure both when separate.
disks = ["."]
if os.stat("/nix/store").st_dev != os.stat(".").st_dev:
    disks.append("/nix/store")

# Keep samples visible even when the runner shuts down before the summary.
# They go to stderr so the key command can still return just the hash.
minimum, peak = sample()
with subprocess.Popen(sys.argv[1:]) as command:
    status = None
    while status is None:
        try:
            status = command.wait(timeout=15)
        except subprocess.TimeoutExpired:
            pass
        available, used = sample()
        for name in available:
            minimum[name] = min(minimum[name], available[name])
            peak[name] = max(peak[name], used[name])

free = ", ".join(f"{name} {mib} MiB" for name, mib in minimum.items())
occupied = ", ".join(f"{name} {mib} MiB" for name, mib in peak.items())
print(f"Lean runner minimum sampled available: {free}; peak sampled used: {occupied}", file=sys.stderr, flush=True)
sys.exit(status if status >= 0 else 128 - status)
