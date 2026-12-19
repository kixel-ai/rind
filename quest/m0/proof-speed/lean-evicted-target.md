# [S] Start Lean proofs after mbx evicts a worktree target

## Goal

Both scoped and full `admin/prove lean` runs start in a worktree whose
mbx-managed `target` link points to an evicted directory, without a separate
Cargo build. During [the SSE2 proof](https://github.com/kixel-ai/rind/pull/1911)
after a host reboot, `mkdir -p target` failed with “File exists” before
Charon ran. A Cargo build restored the directory through mbx.

## Plan

Initialize the managed target through mbx before setting up Charon's build
directories. Preserve toolchain isolation and pruning. Reproduce in a
disposable checkout with a dangling link, verify translation and reuse on the
next run, and check that unrelated files survive pruning. Cover ordinary
checkouts without mbx too.
