# [XS] Dispatched jobs may be listed in any order

## Goal

`gh workflow run <workflow> -f jobs='...'` accepts the jobs in any order, so `jobs='lean cosim'` runs the same jobs as `jobs='cosim lean'`.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`).

- `sh/select-jobs.sh` currently rejects a list that isn't in workflow order. Agents dispatching `prove` hit this on 2026-11-27, for example with `jobs='lean cosim'`. AGENTS.md's examples happen to be in order, so nothing warns them. Keep rejecting unknown job and row names. Workflows key `concurrency` on the raw `inputs.jobs` string (`ctgrind.yml`: `ctgrind-${{ github.ref }}-${{ inputs.jobs }}`), so the same jobs in another order would no longer cancel each other; key it on a canonical order too (found re-reviewing [kixel-ai/rind#1153](https://github.com/kixel-ai/rind/pull/1153)).
