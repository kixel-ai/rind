# [M] Calibrate Lean workers after reducing kernel memory

## Goal

Run more Lake and replay workers within the same budget and fit a 16 GiB hosted runner with room to spare, without weakening any statement or skipping any kernel check.

## Plan

[The proof changes](https://github.com/kixel-ai/rind/pull/2298) reduced single-module elaboration and replay peaks in `Rind.X86_64.MlDsaRoutines`, `Rind.Aarch64.MlKemDecapKey`, `Rind.X86_64.MlKemKeygen` and `Rind.P521Group`. Individual macOS processes include imported modules and cannot size a shared Linux replay environment.

Re-measure Lake elaboration and kernel replay peaks at 1, 2 and 4 workers on Linux. Use the measured peaks to lower the base and per-job figures in `admin/prove` for Lake and replay, updating their comments and the single-worker memory warning. Coordinate with [Linux memory admission](/quest/m0/proof-speed/kernel-replay-memory-admission.md) to reuse measurements and refresh the shared estimates in whichever change lands second.
