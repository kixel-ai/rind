# [S] Make the release-gating suite vartime pass on main

## Goal

The release-gating `quest.toml` test `vartime` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest land watch
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `vartime`

Failed scheduled runs:

- [Check run 49074309348 attempt 1](https://github.com/kixel-ai/rind/actions/runs/49074309348) at `70c732674681f68eb471b2dba2bc1cfdc0e6a706`: [Check](https://github.com/kixel-ai/rind/actions/runs/49074309348/job/150954716400)
