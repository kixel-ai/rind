# [M] Investigate scheduled coverage / gate

## Goal

Kixel Quest measured what the Plan lists and filed it here on its own. For each finding:

1. Diagnose its cause, starting from the culprit's diff and sessions where it has them.
2. Have a second session, one that did not write the diagnosis, try to refute it, and diagnose again when it does.
3. Fix it, accept it with the reason recorded in this Plan, or improve on it further. A fix carries the measurement that shows it.

Then look past the finding: make the related improvements the diagnosis turns up where they fit here, and add the rest as follow-up quests.

## Plan

Each finding keeps the comment Kixel Quest finds it by, so a later run that sees it again adds its sighting here instead of filing it anew.

### `scheduled coverage / gate`: failure

<!-- kixel.quest finding {"series":"scheduled coverage / gate","culprit":null} -->

- Series: [`scheduled coverage / gate`](https://github.com/kixel-ai/rind/actions/runs/46201680678/attempts/1).
- 2026-11-29: 1 against a baseline of 0, +1, at [`9e93bfe`](https://github.com/kixel-ai/rind/commit/9e93bfea0be87e5398a2391c3e0ea2afa6bf12ec). Failed in run 46201680678 attempt 1; no run in the window before passed it.
