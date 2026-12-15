# [S] Uncached bytes jobs print their HOL Light statements in under an hour

## Goal

An uncached `bytes` job in `.github/workflows/prove.yml` on a branch dispatch finishes in under 60 minutes on hosted `ubuntu-24.04` without dropping any check, and its `timeout-minutes` comes back down to about twice the measured time. Measure uncached nightlies and cache-miss pushes on `main` on `public-async` too and size the limit to cover both runners.

## Plan

Measured in [kixel-ai/rind#1842](https://github.com/kixel-ai/rind/pull/1842), [run 49000651237](https://github.com/kixel-ai/rind/actions/runs/49000651237): the job took 88 minutes, of which the ten statement printers took 4604 s, three at a time (one 4 GiB memory slot each on the runner's 16 GiB), and `check` plus `admin/test-hol-axioms` 315 s. The printers' compile plus run times summed to 11,525 s: x86_64's four default-session programs 822 to 1761 s each, its `isolated` session 1304 s, `mlkem_native` 159 s, and aarch64's four programs 684 to 1352 s. Most of each is the run, which loads the proof files with `prove` stubbed. Source size does not predict a program's time (aarch64's programs each load about 1.7 MB past the base yet took 684 to 1352 s), so ordering launches by size would not shorten the tail.

Decided 2026-12-13 (maintainer, /quest-run): "prioritize saving CPU", so ✅ profile the printers and skip top-level work the printed statements don't need, giving each skip an argument that the printed statements stay identical (rejected: splitting printers per target onto a second runner, which costs more runners for the same CPU; a separate compile memory budget).
