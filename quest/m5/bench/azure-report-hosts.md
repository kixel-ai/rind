# [M] Add azure-ci and azure-arm to admin/bench-report

## Goal

`azure-ci` (64-vCPU `Standard_D64ds_v7`, Intel Xeon 6973P-C / Granite Rapids, AVX-512) and `azure-arm` (64-vCPU `Standard_D64pds_v7`, Microsoft Cobalt 200 ARM64, NixOS `aarch64-linux`) are added to `admin/bench-report`'s `HOSTS` (both with `reserve: True`), measured cleanly on reserved cores, and rendered into `docs/benchmarks.md`, `benchmarks/overview*.svg`, `benchmarks/report.json`, and `README.md`, with any gaps over 10% triaged into `benchmarks/gaps.toml` or follow-up quests. `admin/bench-report`'s `cpu_model()` reports the real CPU model on Linux `aarch64` hosts whose `/proc/cpuinfo` lacks `model name`.

Non-goals: adding `azure-dev` (retired in [kixel-ai/dotfiles#1019](https://github.com/kixel-ai/dotfiles/pull/1019) on the same Intel Xeon 6973P-C hardware); refreshing the existing five hosts (owned by [bench-report-refresh](/quest/m1/bench-report-refresh.md)); moving `.github/workflows/bench.yml` onto the Azure runners (owned by [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md)).

## Plan

Decided 2026-12-12 (maintainer): ✅ wait until `azure-ci` is resized to 64 vCPUs and `azure-arm` is provisioned before adding both to `admin/bench-report` in one PR (rejected: adding and collecting `azure-ci` immediately before its resize; adding `azure-arm` to `HOSTS` unmeasured).

- Add `azure-ci` and `azure-arm` to `HOSTS` in `admin/bench-report`, both with `"reserve": True` and `"jobs": 16` (matching `nixos`/`fedora` so builds leave headroom for CI and agents on 64 vCPUs):
  - `azure-ci`: add a `note` identifying it as the report's Intel AVX-512 server host (Granite Rapids, alongside `fedora`'s Zen 5, so the report shows Intel's AVX-512 behavior against every library). Update `fedora`'s `note` so it no longer calls `fedora` "the report's only AVX-512 host".
  - `azure-arm`: add a `note` identifying it as the report's Linux `aarch64` server host (Microsoft Cobalt 200, alongside `kixtop` and `mini`'s Apple Silicon macOS hosts, noting DIT support and whether `rind::cpu::Dit::hold()` applies).
- Fix `cpu_model()` in `admin/bench-report` to fall back to `lscpu`'s `Model name:` before `platform.processor()`, since Linux `aarch64` `/proc/cpuinfo` typically omits `model name` (cover with a unit test in `admin/bench-report-test`). Extend `report()`'s `words` list past `"six"` to cover seven hosts cleanly.
- Confirm `admin/bench-report`'s Linux `reservation()` and `reserve_passes()` work on both hosts (including top-level `ci.slice`, `async.slice`, `user.slice`, `system.slice`, passwordless `sudo -n`, and `thread_siblings_list` on `azure-ci`'s 2-thread SMT cores and `azure-arm`'s single-thread cores).
- Run `admin/bench-report collect --host azure-ci --host azure-arm`. Before triaging any gap over 10%, compare against a second collection of the same commit (per [bench-report-refresh](/quest/m1/bench-report-refresh.md), since CI runners and agents share L3 cache and power budget on both hosts).
- Run `admin/bench-report render --from DIR`, verify `benchmarks/verified.toml` proof marks against both hosts' `rind_cpu` features (including Cobalt 200's Linux `aarch64` feature set), and triage any new >10% gaps into `benchmarks/gaps.toml` or follow-up quests.
- Verify `admin/bench-report render --check`, `admin/bench-report-test`, and `just ci`.

## Hosts

- linux - collects from `azure-ci` and `azure-arm` over Tailscale SSH and renders the report

## Waiting

- kixel-ai/dotfiles: `azure-ci` is resized to 64-vCPU `Standard_D64ds_v7` ([kixel-ai/dotfiles#1019](https://github.com/kixel-ai/dotfiles/pull/1019)) and `azure-arm` (64-vCPU `Standard_D64pds_v7`, Cobalt 200, [kixel-ai/dotfiles `quest/m0/azure-offload/azure-arm-host.md`](https://github.com/kixel-ai/dotfiles/blob/main/quest/m0/azure-offload/azure-arm-host.md)) is provisioned and reachable over Tailscale SSH; check that `gh pr view 1019 -R kixel-ai/dotfiles --json state --jq .state` prints `MERGED`, `ssh azure-ci nproc` prints `64`, and `ssh azure-arm 'uname -m && nproc'` prints `aarch64` and `64`.

## Related

- [azure-bench-workflow](/quest/m5/bench/azure-bench-workflow.md) - switches `.github/workflows/bench.yml` onto the same two Azure hosts
- [bench-report-refresh](/quest/m1/bench-report-refresh.md) - refreshes every host in `HOSTS` (including these two once added) before minor releases
