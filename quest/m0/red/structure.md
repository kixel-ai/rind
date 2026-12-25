# [S] Make the release-gating suite structure pass on main

## Goal

The release-gating `quest.toml` test `structure` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `structure`

Failed scheduled runs:

- [nightly run 51653317889 attempt 1](https://github.com/kixel-ai/rind/actions/runs/51653317889) at `0d729d5311c031cf5dd9930900d12d8ad32e7483`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/51653317889/job/159664703486)
