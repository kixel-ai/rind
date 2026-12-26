# [S] Move the wasm, spec-test and model-check jobs to public-async-arm64

## Goal

On `main`, `build.yml`'s `wasm` job and `prove.yml`'s `spec-server-build` and `spec-tests` jobs run on `public-async-arm64`, as does `model-check` if it passes on azure-arm, leaving `public-async`'s two x86_64 slots to jobs that need them. `TESTING.md` records each moved job's azure-arm wall time.

Non-goals: moving `portable`, `lean`, `qemu`, `cosim`, or `vg`'s x86_64 row, or changing the hosted runners that branches and forks use.

## Plan

Decided 2026-12-25 (`/quest-import` triage): ✅ move the jobs after running each on azure-arm (rejected: moving them untested; closing the issue as mostly covered by [#2839](https://github.com/kixel-ai/rind/pull/2839) and [#2848](https://github.com/kixel-ai/rind/pull/2848)).

`portable` stays because `sh/portable.sh` refuses any host but x86_64 Linux, and `lean` because `admin/prove lean` fails without AVX2. The runner group already admits both workflows on `main` ([kixel-ai/dotfiles#1448](https://github.com/kixel-ai/dotfiles/pull/1448)), and `sh/select-jobs.sh` needs no change.

1. **Verify on azure-arm.** The runners admit these workflows only from `main`, so run each job's command by hand there, under `quest gate`, with the job's own environment, and time it:
   - `wasm`: `nix develop .#wasm --command sh/wasm.sh`
   - `spec-server-build`: `nix develop .#prove --command admin/prove spec-server`
   - `spec-tests`, for each `SPEC_TESTS_GROUP` in the matrix, with `SPEC_TESTS_SERVER` naming a copy of that binary: `nix develop .#prove --command admin/prove spec-tests`
   - `model-check`: `nix develop .#prove --command admin/prove model-check`
2. **Move** each job that passes within its `timeout-minutes` by changing the label in its `runs-on`. `spec-tests` executes the binary `spec-server-build` links, so those two move together or not at all. If `model-check` fails or overruns, leave it on `public-async`, record why in `TESTING.md`, and file an issue for any real defect.
3. **Guard** the pair in `sh/test_prove_nightly.py`: `spec-server-build` and `spec-tests` evaluate to the same runner in every context `test_keys_match_their_jobs_runners` covers.
4. **Document** in `TESTING.md`: the runner list under "Scheduled workflows", and "Proofs on public-async-arm64", which says the spec tests and `model-check` stay, with a table of wall times and limits.

After landing, confirm the moved jobs in the next scheduled runs.

The spec tests and `model-check` compare Lean with the rind built for the host, so moving them swaps the x86_64 backend for the aarch64 one as the Rust side. Say so in `TESTING.md`.

Open PRs that overlap: [#2789](https://github.com/kixel-ai/rind/pull/2789) edits `build.yml`, [#2796](https://github.com/kixel-ai/rind/pull/2796) edits `prove.yml` and `TESTING.md`, and [#2739](https://github.com/kixel-ai/rind/pull/2739) removes the SLH-DSA spec group.

## Closes

- [#2814](https://github.com/kixel-ai/rind/issues/2814)
