# [S] admin/bench-report renders the same marks in every clone

## Goal

`admin/bench-report render` decides whether a host's results ran a `benchmarks/verified.toml` entry's `since` from data every clone holds, so `just ci`'s `bench` check (`render --check`) passes or fails the same way whatever branches a clone once fetched.

## Plan

Found by [kixel-ai/rind#1811](https://github.com/kixel-ai/rind/pull/1811)'s full local checks, on main at 0ec00a2ab ([kixel-ai/rind#1797](https://github.com/kixel-ai/rind/pull/1797)).

- `measured_since` runs `git merge-base --is-ancestor <since> <commit>` on each host's data `commit`, and counts a commit the clone lacks as not descending. Refreshes measure the head of their own branch, which a squash merge never puts on main: `benchmarks/data/{nixos,kixtop,mini}.json` name f5a6f4784 (from the deleted `quest/m2/bench/report-refresh`), and `desktop.json` 208eab198 (from the deleted `chore/refresh-benchmark-report`). A clone that fetched those branches finds both descend from the ML-KEM-768 encapsulation entries' `since` (134dbad4) and renders ✓, where main's committed BENCHMARKS.md, rendered without them, has ?. So `just ci` fails `bench` with "out of date" there, on main's own tree.
- Fix: have `collect` record beside `commit` the main commit it builds on (`git merge-base <commit> origin/main`, the main parent of a refresh's merge), and have `measured_since` test `since` against that, since every clone holds main's history. Backfill the field in the existing data files from those merges' main parents (79e144236 for f5a6f4784, 91af49547 for 208eab198), and have `render` refuse data without it.
- Add an `admin/bench-report-test` case whose result commit the clone lacks, to show the marks don't depend on it.
