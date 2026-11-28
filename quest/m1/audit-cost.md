# [L] Audit build and CI cost

## Goal

Run the `cost` audit: `quest audit cost` prints what it checks, what each finding becomes, and how to plan its next run.

## Plan

Keep targeted mutation runs. Before optimizing the weekly changed-lines campaign, trace its survivors to distinct missing behavioral tests or fixes, equivalent mutants and pin maintenance. Pair those outcomes with each run's summed job time and the triage effort the record supports. [The adapter campaign](https://github.com/kixel-ai/rind/pull/792) found that a reversed ticket-length check could pass its tests. The old per-PR campaign's hours do not price the weekly job. Use the weekly evidence to recommend keeping, narrowing or retiring the schedule. Invest in focused tests with full-suite fallback for survivors only if the campaign earns its cost.

## Audit

- cost

## Required

- [m0](/quest/m0/README.md) - the audit runs after it
