# [S] Make the release-gating suite vartime pass on main

## Goal

The release-gating `quest.toml` test `vartime` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `vartime`

Failed scheduled runs:

- [nightly run 52831471149 attempt 1](https://github.com/kixel-ai/rind/actions/runs/52831471149) at `970900a70c7b5bd45fc50c023ea82b756dd25576`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/52831471149/job/163542432055)
