# [S] prove's lean job finishes instead of losing its runner

## Goal

`prove`'s `lean` job, which builds the whole Lean tree on `ubuntu-24.04`, finishes on every run instead of losing its runner part way through, so a dispatch on a branch gives a result and a failure on main means a broken proof.

## Plan

- On 2026-11-30 three `lean` jobs ended with "The runner has received a shutdown signal" and exit 143, inside the job's 90-minute limit: main's [run 46373341273](https://github.com/kixel-ai/rind/actions/runs/46373341273) at 31 minutes, and two dispatches on [kixel-ai/rind#1273](https://github.com/kixel-ai/rind/pull/1273)'s branch, [run 46378539638](https://github.com/kixel-ai/rind/actions/runs/46378539638) at 29 minutes and [run 46388167298](https://github.com/kixel-ai/rind/actions/runs/46388167298) at 39. Main's other runs that day passed in about 54 minutes ([run 46378755554](https://github.com/kixel-ai/rind/actions/runs/46378755554)), building the same 209 Aeneas modules and the rest of the tree with no Lake cache hit.
- All three ended in the same stretch of the build, past `RindIsa.X86_64` and VG's ML-KEM models, two of them right after `Rind.X86_64.Mulx4xModel` built (3595 and 3597 of 3704), each after 3.5 to 7 minutes in which no module finished. A runner that stops answering under memory pressure ends this way. The modules #1273 adds each build from scratch in seconds under 0.8 GB.
- A fourth, [run 46453574037](https://github.com/kixel-ai/rind/actions/runs/46453574037) on #1273's branch, ended at 70 minutes with "The hosted runner lost communication with the server", which GitHub says a runner starved for CPU or memory reports, and left no log; main's five `lean` runs that afternoon passed in about 54 minutes. The same build, `admin/prove lean` at that head on `desktop` (24 threads, 61 GB, no Lake cache host), passed in 12 minutes of wall time, its largest process peaking at 9.3 GB of RSS (`time -v`), more than half the hosted runner's 16 GB.
- Find the modules in flight there and their peak RSS (`quest/m2/lean-modules.md` measures the five largest files), then make the job fit, by capping Lake's parallelism while they build, splitting them, or moving the job to a larger runner, and say which in the PR.
