# [S] Make the release-gating suite vartime pass on main

## Goal

The release-gating `quest.toml` test `vartime` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `vartime`

Failed scheduled runs:

- [nightly run 51835490777 attempt 1](https://github.com/kixel-ai/rind/actions/runs/51835490777) at `8788a13dc91eceb796ee0822ab790ea3122bb97a`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/51835490777/job/160254057060)
