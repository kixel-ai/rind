# [S] Extract importable admin/lean_ledger.py, cache bench-live-test, and trim PR live-test overhead

## Goal

Finish [PR #3307](https://github.com/kixel-ai/rind/pull/3307)'s shared ledger extraction, eliminate the +6–9s PR live-test overhead introduced by [PR #3275](https://github.com/kixel-ai/rind/pull/3275) on `[tests.bench]` and `[tests.ledger]`, and single-source the `AVX2_KERNELS` feature profile missed by [PR #3318](https://github.com/kixel-ai/rind/pull/3318):

1. **Extract a real importable `admin/lean_ledger.py` (`#3307`):**
   - Move `axiom_rows(root, files)`, `lean_files(root)`, `tcb_check`, and registry/module validation out of the `admin/ledger` CLI script into an importable `admin/lean_ledger.py` taking `root: Path` explicitly and returning structured group keys (`"abi"`, `"hol"`, `"fiat-crypto"`, `"vale"`, `"aws-saw"`, `"aws-nsym"`) instead of English-prose substrings.
   - Remove `runpy.run_path(os.path.join(ROOT, "admin/ledger"))` (`admin/bench-report:3673`), the argless `@functools.cache` ignoring `ROOT` (`admin/bench-report:3665`), the uncaught `ValueError` traceback on `check_stated_modules()`/`lean_registry.check()`, and the synthetic fake `admin/ledger` file in `admin/bench-report-test:46-68`. Extract `admin/proof_quotes.py` as well if needed to drop subprocess shelling inside `axiom_rows()` (`admin/ledger:476`) and `check_translation_boundaries()`.
2. **Eliminate the 18-subprocess and 4,473-file live ledger bottleneck (`#3275`):**
   - Replace `admin/ledger:check_translation_boundaries()` (`admin/ledger:783-864`, 2.53s) spawning 18 `python3 admin/lean-translations` subprocesses and importing `unittest.mock.patch` in production CLI code with an in-process call over one loaded `lean_copies.manifest(ROOT)`.
   - Speed up `admin/ledger-test --live`'s `test_every_lean_file` (~3.5s, 95% of `ledger-test --live`) directly so `[tests.ledger]` stays `cache = true` and diff-free (do not diff-scope a cached task against `QUEST_BASE`, which would let nightly `--all` reuse a partial PR pass), or—only if the full sweep remains slow after optimizing the reference lexer—split it into its own `cache = false` task that runs full on nightly while keeping `[tests.ledger]` cached and diff-free.
   - Fix `admin/ledger-test:865` CLI parsing (`sys.argv[1:] == ["--live"]` breaks `--live -v` / test filters) and move fixture setup (`admin/ledger-test:889-918`, `admin/bench-report-test:125-138`) into `setUpModule()` so `python3 -m unittest` discovery stays isolated. Restore `ab.rows` via `patch.object` in `admin/apple-bytes-test:193-197`.
3. **Split Git-history-free live checks out of `admin/bench-live-test` (`#3275`):**
   - Because `admin/bench-live-test` runs `git merge-base --is-ancestor` against `HEAD` (`admin/bench-report:2158-2180`, `test_checked_in_hosts_name_their_main_commit`), caching the whole suite by file contents would let a branch-only `since` commit pass on a PR and be reused after squash-merge. Either split off only the Git-history-free tests (those that never reach `measured_since`, `_git_commit`, or `_is_ancestor`) into a `cache = true` task while keeping the ancestry checks in an uncached task, or keep the split `bench-live-test` task `cache = false` with narrower `paths` than `[tests.bench]`.
   - Cache `ab.routines()` and `pb.routines()` in `LiveAppleBytes.setUpClass` and delete the unused `ZEN3` dict at `admin/bench-live-test:37`.
4. **Single-source `AVX2_KERNELS` metadata & fix `#3318` leftovers:**
   - Define the `AVX2_KERNELS` feature list once in `admin/verified.py` (or a shared profile table checked against `rind/src/low/x86_64/cpu.rs`), update the 3 `admin/bench-live-test` fixtures (`:73, 110, 270`) and the 8 legacy `?` rows in `benchmarks/verified/{curve25519,hash,mlkem}.toml` still missing `"sse4.1"`, and add a synthetic feature-bitmask unit test in `rind/src/low/x86_64/cpu.rs` exercising `HaveAvx2` and `HaveAvx512Vl` with `AVX2_KERNELS & !SSE41` (closing `#3277`'s dead `avx2_kernels_need_sse41` runtime branch).

Non-goals: reverting `#3275`'s fixture isolation, weakening any live invariant or `admin/tcb-allowlist` check, or duplicating broader `admin/` pruning in [prune-admin-tooling](/quest/m4/prune-admin-tooling.md).

## Plan

Decided 2027-01-02 (Orchestrator, `/quest-plan` 23-PR audit): ✅ optimize `#3275` + `#3307` in place rather than reverting `#3275`—extracting `admin/lean_ledger.py` (`root: Path` + structured group keys), replacing `check_translation_boundaries`'s 18 subprocesses, speeding up `test_every_lean_file` without diff-scoping cached `[tests.ledger]`, splitting Git-history-free live checks from `git merge-base` ancestry checks (never caching `HEAD`-ancestry tests by file contents), and folding in `#3318`/`#3277`'s `AVX2_KERNELS` metadata single-sourcing (rejected: reverting `#3275`; diff-scoping cached `[tests.ledger]`; caching `git merge-base` ancestry tests; shell path-gating inside `sh/tasks/bench.sh`).

Implementation steps:

1. **Extract `admin/lean_ledger.py` (and `admin/proof_quotes.py` if needed):**
   - Move shared ledger data/validation logic into `admin/lean_ledger.py` with explicit `root: Path` and structured group IDs; update `admin/ledger`, `admin/bench-report` (clean `error:` handling, `_describe_ledger_group` on structured IDs, cache keyed by `root`), `admin/ledger-test`, and `admin/bench-report-test` (deleting the synthetic `admin/ledger` script).
   - Replace `check_translation_boundaries()`'s 18 subprocesses and `unittest.mock.patch` with direct in-process calls over one loaded manifest.
2. **Optimize `test_every_lean_file` and split `bench-live-test` soundly:**
   - Parse `--live` cleanly in `admin/ledger-test`, optimize the `test_every_lean_file` lexer comparison so `[tests.ledger]` remains `cache = true` and diff-free (or move it to a separate `cache = false` task if still slow), and move fixture patching into `setUpModule()`.
   - Cache `ab.routines()`/`pb.routines()` in `LiveAppleBytes.setUpClass`, delete unused `ZEN3`, and split `bench-live-test` with `cache = false` for any test touching `measured_since`/`_git_commit`/`_is_ancestor` (caching only Git-history-free live checks, with complete `quest.toml` `paths`/`inputs` verified by `sh/test_affected.py`).
3. **Single-source `AVX2_KERNELS` and test `HaveAvx2`/`HaveAvx512Vl` feature masks:**
   - Share the `AVX2_KERNELS` feature list between `admin/verified.py` / tests and assert parity with `rind/src/low/x86_64/cpu.rs`, fixing `admin/bench-live-test:73, 110, 270`, the 8 `?` rows in `benchmarks/verified/{curve25519,hash,mlkem}.toml`, and adding a synthetic feature-mask unit test for `HaveAvx2` and `HaveAvx512Vl` without `SSE41`.
4. **Verify and measure:**
   - Report before/after wall times for `sh/tasks/ledger.sh`, `sh/tasks/bench.sh`, and the new cached `bench-live` task in the PR body.
   - Run `admin/bench-report-test`, `admin/ledger-test`, `admin/ledger-test --live`, `admin/bench-live-test`, `admin/apple-bytes-test`, `sh/test_affected.py`, and `just ci`.

## Hosts

- linux - runs Python self-tests, `sh/test_affected.py`, and `just ci`

## Related

- [Consolidate and shrink the 118k-LOC admin/ verification tooling tree](/quest/m4/prune-admin-tooling.md) - broader `admin/` helper consolidation after VG pruning settles
