# [S] Make the release-gating suite fixtures pass on main

## Goal

The release-gating `quest.toml` test `fixtures` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `fixtures`

Failed scheduled runs:

- [nightly run 53033962846 attempt 1](https://github.com/kixel-ai/rind/actions/runs/53033962846) at `f3d549ff2fa2928a0811dbd1001116c678eb7541`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/53033962846/job/164217159522)
