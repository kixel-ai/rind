# [S] Cache hol_axioms statements in prove.yml's bytes job on hosted runners

## Goal

`.github/workflows/prove.yml`'s `bytes` job caches `hol_axioms`'s generated statement archive (`~/.cache/rind/translations/hol-axioms-*.tar.gz`) via `actions/cache` on hosted `ubuntu-24.04` runners under `--fast` / `push` mode, cutting `bytes` wall time from 28 to 48 minutes down to ~3 to 5 minutes whenever HOL Light theorem statements and `thirdparty/s2n-bignum` are unchanged, while keeping strict uncached regeneration on nightly, `workflow_dispatch`, and release gates.

Non-goals: skipping `admin/prove-bytes check`, `admin/hol-axioms check`, `admin/test-hol-axioms`, or `admin/apple-bytes check` (all comparisons still run on every `bytes` run, including cache hits).

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`):

- ✅ Place in `m0` as a standalone quest beside [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) so `bytes` stops burning 28 to 48 hosted runner-minutes compiling and running `axioms.native` cold on every push (rejected: merging into `prove-lean-time-limit.md`, since `bytes` is independent of Lean and lands cleanly in its own small PR).
- ✅ Bare `admin/prove bytes` stays strict by default (bypassing the statement cache when strict/uncached is requested in nightly/release runs) while `--fast` (used on `push` / 6-hour batches) restores and saves `~/.cache/rind/translations/hol-axioms-*.tar.gz` through `actions/cache`.

Approach:

1. **Why `bytes` is slow on hosted runners today:**
   - `admin/prove`'s `hol_axioms()` (`admin/prove:1617-1638`) already content-addresses `statements.json` under `hol-axioms-<sha256>` in `~/.cache/rind/translations` (hashing the `hol-light` dev shell derivation, `hol_axioms_print`, `hol_light_compile`, `thirdparty/s2n-bignum`, and `axioms-inlined.ml`).
   - Hosted `ubuntu-24.04` runners have no `~/.config/artifact-cache/url` and no `actions/cache` step in `prove.yml`'s `bytes` job, so every single push rebuilds `axioms.native` cold (taking 28 to 48 minutes; e.g. 48m 47s in [run 47957956966](https://github.com/kixel-ai/rind/actions/runs/47957956966)).
2. **Cache `hol-axioms` on `--fast` / `push` runs:**
   - Add a `hol-axioms` key/cache step (or `actions/cache` on `~/.cache/rind/translations` keyed by `admin/prove`'s `hol-axioms-*` key) to `prove.yml`'s `bytes` job when `github.event_name == 'push'` (and future `mode == 'push'` from [one-nightly](/quest/m0/nightly-green/one-nightly.md)).
   - Ensure strict mode (`schedule`, `workflow_dispatch`, `release-checks.yml`, and bare `admin/prove bytes` without `--fast` when no local cache is desired, or via a `--no-cache` / strict flag) never trusts a cached `statements.json`, while saving a freshly verified entry on `main` for subsequent `--fast` pushes.
   - Keep `admin/prove-bytes check`, `admin/hol-axioms check`, `admin/test-hol-axioms`, and `admin/apple-bytes check` running unconditionally on every `bytes` run so an edit to a committed Lean axiom file or Rust assembly still fails immediately even on a cache hit.
3. **Validation:**
   - Measure before/after wall time of `bytes` on hosted `ubuntu-24.04` (cold strict run vs warm `--fast` hit) and verify that editing a committed generated axiom file still fails `bytes` on a cache hit.

## Related

- [prove-lean-time-limit](/quest/m0/nightly-green/prove-lean-time-limit.md) - owns `--fast` mode and hosted caching for `lean`
- [one-nightly](/quest/m0/nightly-green/one-nightly.md) - wires `prove.yml` `push` vs `full` modes into the 6-hour/weekly batch
