# [S] Make the release-gating suite nostd pass on main

## Goal

The release-gating `quest.toml` test `nostd` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `nostd`

Failed scheduled runs:

- [nightly run 53197954054 attempt 1](https://github.com/kixel-ai/rind/actions/runs/53197954054) at `99e900cace59e82ad96e6bc43c21424624753320`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/53197954054/job/164738376397)
