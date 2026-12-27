# [S] Respect root cpuset partitions in admin/bench-report

## Goal

Update `admin/bench-report`'s Linux core selection and `reservation()` to respect root cpuset partitions (reading `/sys/fs/cgroup/cpuset.cpus.effective`, skipping non-`member` slices, and genuinely clearing runtime `AllowedCPUs` / `cpuset.cpus` on release and timer expiry) so `collect --host nixos` neither revokes an active `bench.slice` nor blocks subsequent on-demand `bench.slice` starts.

Non-goals: adding cross-repo lock coordination in `kixel-ai/dotfiles` (clearing runtime `AllowedCPUs` on release and skipping active partitions suffices for `rind`; any future `dotfiles` shared lock would be filed in `kixel-ai/dotfiles` only if mid-run overlap actually causes issues).

## Hosts

- linux - exercises Linux cgroup cpuset reservation unit tests and live verification on `nixos` (systemd 262, Linux 6.18.63)

## Plan

Culprit PR: [kixel-ai/rind#1103](https://github.com/kixel-ai/rind/pull/1103) (`881d86c29`) introduced `reservation()` in `admin/bench-report` (lines 685–727); [kixel-ai/rind#1234](https://github.com/kixel-ai/rind/pull/1234) (`65ccf7089`) added multi-pass hybrid support.

### Root cause

1. **Stale `AllowedCPUs` after release breaks on-demand `bench.slice`:** `kixel-ai/dotfiles#1435` runs `bench.slice` on demand on `nixos` (AMD Ryzen 9 5900XT, 32 logical CPUs, NixOS Linux 6.18.63 per `benchmarks/data/nixos.json:7-12`), stopping it between `moq-dev/bench` jobs so all 32 CPUs return to the root partition. When `bench.slice` is idle, `/sys/fs/cgroup/cpuset.cpus.effective` is `0-31`. Writing `AllowedCPUs=0-31` (`everything = f"0-{cpu_count() - 1}"`, or even `root_effective`) on release (lines 697–700) still populates explicit `cpuset.cpus` on sibling slices (`user.slice`, `system.slice`, etc.), causing the kernel to reject the next on-demand `bench.slice` start with `root invalid (Cpu list in cpuset.cpus not exclusive)`.
2. **Active partitions are overwritten and picked as candidates:**
   - `reserve_passes()` (`admin/bench-report:634-646`) derives candidates from `list(range(cpu_count()))` and `core_type_cpus(...)` without intersecting `/sys/fs/cgroup/cpuset.cpus.effective`. On `nixos`, `reserved_cpus()` picks `[14, 15, 30, 31]`, all inside `bench.slice`'s `8-15,24-31`.
   - `reservation()` (`admin/bench-report:685-727`) enumerates every `*.slice` in `/sys/fs/cgroup` without checking `cpuset.cpus.partition` (line 696), computes `others` from `range(cpu_count())` (line 695), and sets `AllowedCPUs={others}` on all slices (lines 718–719), revoking any active root cpuset partition.
3. **TOCTOU window before `reserve_lock()`:** `run()` (`admin/bench-report:1069-1071`, `1129`, `1203`) calls `reserve_passes()` before the Cargo build and before acquiring `reserve_lock()`, leaving a wide window for `bench.slice` to start during the build before `reservation()` runs.

### Implementation steps

Keep diffs tightly localized to `admin/bench-report` lines 595–728 and `run()`'s reservation setup to avoid merge conflicts with open PRs touching other parts of `admin/bench-report`. Note that `.github/CODEOWNERS:30` owns `/admin/bench-report @kixelated`, so the implementation PR will require `@kixelated` review per `CONTRIBUTING.md#signed-foundations` (and should record `quest pr caused-by` against PR [#1103](https://github.com/kixel-ai/rind/pull/1103)).

1. **Intersect candidates with `/sys/fs/cgroup/cpuset.cpus.effective`:**
   - Add a helper reading `/sys/fs/cgroup/cpuset.cpus.effective` via `parse_cpu_list(...)` (falling back or failing clearly if absent/unreadable on Linux).
   - In `reserve_passes()`, intersect `list(range(cpu_count()))` and `core_type_cpus(...)` candidates with the root effective CPUs so cores owned by an active root partition (such as `bench.slice`) are never selected.
2. **Move CPU selection after `reserve_lock()` in `run()`:**
   - Replace pre-lock truthiness checks on `reserved` (`admin/bench-report:1073,1106,1122,1129`) with `args.reserve`, and compute `passes` and `reserved` only after `lock = reserve_lock()` succeeds.
3. **Skip non-`member` slices and genuinely clear runtime `AllowedCPUs` on release:**
   - In `reservation()`, compute `others` from `/sys/fs/cgroup/cpuset.cpus.effective` minus `cpus` (never `range(cpu_count())`).
   - Skip any top-level `*.slice` whose `/sys/fs/cgroup/<s>/cpuset.cpus.partition` is not `member` (e.g., `root` or `isolated`).
   - Replace the `AllowedCPUs={everything}` release command (both in `finally` and in the `RESERVE_RELEASE_UNIT` failsafe timer) with a cleanup that genuinely clears the runtime `AllowedCPUs` drop-ins and empties `/sys/fs/cgroup/<s>/cpuset.cpus` (working around systemd 262's quirk where empty `AllowedCPUs=` leaves `cpuset.cpus` populated: remove only the runtime `AllowedCPUs` drop-in this run created under `/run/systemd/system.control/<s>.d/`—never `systemctl revert`, which also deletes persistent `/etc/systemd/system` drop-ins on non-NixOS hosts—then run `systemctl daemon-reload` and clear `/sys/fs/cgroup/<s>/cpuset.cpus`). Verify the exact cleanup sequence live on `nixos` (systemd 262 + kernel 6.18.63).
4. **Add unit tests in `admin/bench-report-test`:**
   - Extend `class Reserve` (`admin/bench-report-test:1910-1950`) with tests covering `reserve_passes()` effective-CPU intersection, `reservation()` skipping non-`member` partition slices, `others` derived from effective CPUs, and both normal release and `RESERVE_RELEASE_UNIT` timer cleanup commands.
5. **Verify locally and live on `nixos`:**
   - Run `just ci` locally.
   - Verify live on `nixos` (systemd 262 + Linux 6.18.63) in both states: (a) with `bench.slice` idle, run a targeted `admin/bench-report collect --host nixos` (or reservation smoke test), confirm `/sys/fs/cgroup/<s>/cpuset.cpus` is empty on sibling slices after release, and confirm `bench.slice` can start cleanly afterward without `root invalid`; (b) with `bench.slice` active, confirm `admin/bench-report` picks cores outside `bench.slice`, leaves `bench.slice`'s partition intact, and releases cleanly.

### Remaining verification

Eight local reservation tests pass, including release and timer cleanup against temporary cgroup files. On nixos with systemd 262, verify an idle reservation clears inherited sibling masks on release and allows a later `bench.slice` start. Repeat with an active partition and confirm `bench.slice` keeps its CPUs and the reservation selects CPUs outside it. Run `just ci` with access to the Nix daemon.

## Closes

- [kixel-ai/rind#2979](https://github.com/kixel-ai/rind/issues/2979)

## Related

- [Refresh the benchmark report before rind 0.7.0](/quest/m5/bench-report-refresh.md) - runs admin/bench-report collect on nixos
