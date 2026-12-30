# [S] Make the release-gating suite site pass on main

## Goal

The release-gating `quest.toml` test `site` passes again in `main`'s scheduled runs. Fix its cause and delete
this quest, or delete it to accept the failure with the decision recorded in that pull request. quest-land
filed it from a red scheduled run and adds each new failing unit or test here; a later green run deletes nothing.

## Plan

Failing units and tests:

- `replay failures keep audit pages and demote only Rinds ✓s after two failures`
- `site`

Failed scheduled runs:

- [nightly run 52610584145 attempt 1](https://github.com/kixel-ai/rind/actions/runs/52610584145) at `34336aef8f91e7b4f8474d6babf1b9c2d84689d1`: [check / Check](https://github.com/kixel-ai/rind/actions/runs/52610584145/job/162799769195)
