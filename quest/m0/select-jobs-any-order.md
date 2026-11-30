# [XS] Dispatched jobs may be listed in any order

## Goal

`gh workflow run <workflow> -f jobs='...'` accepts the jobs in any order, so `jobs='lean cosim'` runs the same jobs as `jobs='cosim lean'`.

## Plan

Planned with the maintainer on 2026-11-27 (`/quest-run`).

- `sh/select-jobs.sh` accepts the entries, and a job's row values, in any order. It still rejects a duplicate, an unknown name, and spacing other than single spaces. The JSON it prints stays in workflow order, so `jobs='lean cosim'` and `jobs='cosim lean'` select the same jobs.
- The ordering rule also applies to `ctgrind`. Its concurrency group still uses the text typed by the requester, so two spellings of the same selection can run side by side.
