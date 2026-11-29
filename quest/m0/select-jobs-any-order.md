# [XS] Dispatched jobs may be listed in any order

## Goal

`gh workflow run <workflow> -f jobs='...'` accepts the jobs in any order, so `jobs='lean cosim'` runs the same jobs as `jobs='cosim lean'`.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`).

- `sh/select-jobs.sh` accepts the entries, and a job's row values, in any order. It still rejects a duplicate, an unknown name, and spacing other than single spaces. The JSON it prints stays in workflow order, so `jobs='lean cosim'` and `jobs='cosim lean'` select the same jobs.
- A workflow whose concurrency group reads `inputs.jobs`, which `ctgrind` does, still requires the workflow's job order and a job's matrix order. One selection then has one spelling and one group, which cancels a duplicate run.
