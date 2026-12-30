# [M] Fix nightly prove/lean 6-hour timeout and partial verdict persistence

## Goal

Bring nightly `prove / lean` (`.github/workflows/nightly.yml` → `prove.yml` `mode: push`) reliably well under GitHub Actions' 360-minute (6-hour) hard timeout on `azure-x64` and close [kixel-ai/rind#3209](https://github.com/kixel-ai/rind/issues/3209):

1. Eliminate the multi-hour `kernel-replay` stall observed in nightly run [52610584145](https://github.com/kixel-ai/rind/actions/runs/52610584145) (where workers each spent `>640s` replaying chunks packing 5–11 `Rind.MlDsaSeed*` `decide +kernel` modules together) and eliminate avoidable 3.5-hour cold Lake rebuilds of unchanged upstream/VG/Mathlib libraries in `mode: push`.
2. Update `.github/workflows/prove.yml:586-596`'s self-hosted `LEAN_NUM_THREADS=3` / `RIND_PROVE_BUILD_THREADS=4` pins, which [#3199](https://github.com/kixel-ai/rind/pull/3199) left unchanged while cutting their budget from 27 to 18 GiB, from peak-RSS measurements on the runner so `azure-x64` uses its actual memory headroom safely without OOMing.
3. Persist already-verified per-module `lean.d` verdicts incrementally (or on timeout/failure before job cancellation) without ever publishing the top-level passing `lean-<hash>` key—so a mid-run failure or timeout never forces the next nightly run to start completely cold, while keeping `mode: full` (Sunday weekly) strictly uncached.
4. Confirm a green scheduled `nightly.yml` run (`prove / lean` + `regenerate` green, `promote` no longer failing with `Incomplete nightly evidence`).

Non-goals: weakening kernel replay, lowering `mode: full` (weekly) strictness, caching unverified modules or writing a top-level `lean-<hash>` verdict key for an incomplete run, fixing `admin/sail/provenance` (owned by [regenerate-sail-provenance](/quest/m0/regenerate-sail-provenance.md)), or changing local host-slot admission (`admin/memory-budget` / `sh/memory-cap.sh`, settled by [#3199](https://github.com/kixel-ai/rind/pull/3199)).

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ plan this dedicated `[M]` quest in `m0/proof-speed/` to resolve the 6-hour nightly `prove / lean` timeout (`#3209`) in parallel with [regenerate-sail-provenance](/quest/m0/regenerate-sail-provenance.md) (rejected: leaving `#3209` solely to long-running `slean`/slot quests while nightly fails every night).

Evidence from nightly run [52610584145](https://github.com/kixel-ai/rind/actions/runs/52610584145) (2026-12-29, head `34336aef8`):
- `prove / lean` ran on `azure-x64-kx-async-2` with `RIND_PROVE_BUILD_THREADS=4` and `LEAN_NUM_THREADS=3` (then budgeted at `11 + 4/thread` GiB for the build and `8 + 6/worker` for replay; `#3199` has since measured `6 + 3` and `8 + 3` on a local host and updated the comment, not the pins).
- Lake spent ~3h25m (`21:11Z`–`00:36Z`) rebuilding 18k+ targets including `Batteries`/`Mathlib`/`VerifiedGarbage`, then `kernel-replay` ran >2h35m (`00:36Z`–`03:11Z`) before GitHub Actions cancelled the job at `6h0m19s` while 3 workers were still stalled `>640s` on `Rind.MlDsaSeed44..87` chunks (`admin/kernel-replay.lean:69-138` packs up to `chunkSize = 16` / `chunkWeight = 320_000_000` with `evaluationWeight = 8_000_000`, grouping five 7-goal `MlDsaSeed87/Row1..5` `decide +kernel` modules into a single chunk).
- Because `.github/actions/prove/action.yml:85-100` only runs `actions/cache/save` on `steps.passed.outcome == 'success'` and `admin/prove_lib/replay.py:59-60` only runs `admin/kernel-replay-cache.py --publish` after every chunk finishes, the 6-hour cancellation threw away every single verified module verdict—leaving the next nightly cold too.

Implementation steps:

1. **Profile and fix the `Rind.MlDsaSeed*` replay bottleneck and cold build causes:**
   - Profile `admin/kernel-replay.lean` on `Rind.MlDsaSeed*` and inspect why chunk packing and/or kernel evaluation (`decide +kernel` over `enoughA` in `proofs/Rind/MlDsaSeed*/Row*.lean`, `evaluationWeight` / `chunkWeight` in `admin/kernel-replay.lean:69-138`) took `>640s` per worker; split/reweight `MlDsaSeed` chunks (or raise `evaluationWeight` so each heavy `decide +kernel` module replays in its own parallel chunk instead of serializing 5–11 of them in one worker) and check whether `#3173`/`#3087` regressed `MlDsaSeed` replay cost.
   - Check why nightly `52610584145` rebuilt `Batteries`/Lake dependencies from scratch (verify `admin/lake-cache-sync` / `ARTIFACT_CACHE_URL` / runner local cache retention on `azure-x64-kx-async-*` and ensure unchanged dependency/VG `.olean`s hit cache cleanly).
2. **Right-size `.github/workflows/prove.yml` runner concurrency from measurements on the runner:**
   - Measure actual full-run build and `kernel-replay` peak RSS on `azure-x64`, check them against `#3199`'s formula, and raise `RIND_PROVE_BUILD_THREADS` and `LEAN_NUM_THREADS` in `.github/workflows/prove.yml:590-596` within the runner's real memory budget so full builds and replays finish well inside 360 minutes.
3. **Persist verified per-module `lean.d` verdicts safely without tainting passing keys:**
   - Schedule chunks after their local imports have passed replay or have valid cache hits, prioritizing the heaviest ready chunks. After each successful chunk, checkpoint only verified modules and their full local import closure under `.tmp/prove/keys/lean.d`. Keep the full axiom audit on every replay and preserve `admin/kernel-replay.lean`'s rule that a missing import marker forces replay of every importer.
   - Stop early enough before the 360-minute limit for `.github/actions/prove/action.yml` to save that partial directory on `refs/heads/main` under a distinct non-passing key. Restore it by prefix only in `mode: push`. Reserve `lean-<hash>` and the top-level `.tmp/prove/keys/lean` marker for a complete pass.
   - In `admin/kernel-replay-cache-test`, split the `Trial.A` → `Trial.B` → `Trial.C` import chain across chunks. Interrupt after A and B pass, restore the checkpoint, and assert that replay skips A and B and checks C. Remove A's marker and verify that B replays too. In `admin/prove-lib-test` and the workflow tests, verify that a failed or partial run never publishes an unverified module or a passing key and that `mode: full` ignores partial verdicts.
4. **Verify end-to-end:**
   - Record before/after `MlDsaSeed*` replay time, total `prove / lean` wall time, and peak RSS on `azure-x64` in the PR body.
   - Run `admin/prove-lib-test`, `admin/lean-modules-test`, `just prove lean --changed`, and `just ci`.

## Hosts

- x86_64 - profiles `kernel-replay` and measures `prove / lean` memory and wall time on `azure-x64`

## Closes

- [#3209](https://github.com/kixel-ai/rind/issues/3209)

## Related

- [Re-export Sail provenance and gate recipe drift in CI](/quest/m0/regenerate-sail-provenance.md) - fixes the companion `regenerate / regenerate` failure from `#3209`
- [Pin slean and run hybrid slean builds with stock Lean replay](/quest/m0/proof-speed/slean-hybrid-builds.md) - cuts elaboration wall time further
- [Verify scheduled replay and stable promotion for rind 0.6.0](/quest/m0/unwedge-rind-0-6-0-release.md) - unblocked once nightly turns green
