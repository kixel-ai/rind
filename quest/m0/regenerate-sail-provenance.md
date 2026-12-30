# [S] Re-export Sail provenance and gate recipe drift in CI

## Goal

Re-export `admin/sail/provenance` on Linux AArch64 via `admin/sail-snapshot --write` so full `admin/regenerate` passes on `main`, and add an offline PR-tier `recipe SHA256` drift check in `just ci` so edits to `admin/sail-snapshot` or `admin/import-sail` fail before merge instead of breaking nightly `regenerate`.

## Hosts

- linux - runs full `nix develop .#regenerate --command admin/regenerate` and `just ci`
- aarch64 - runs the pinned Sail 0.20.3 `sail-Linux-aarch64.tar.gz` release binary via `admin/sail-snapshot --write` on `azure-arm`

## Plan

### Root cause

Nightly [run 52610584145](https://github.com/kixel-ai/rind/actions/runs/52610584145) (`headSha` `34336aef8f91e7b4f8474d6babf1b9c2d84689d1`, no newer nightly run exists) failed `regenerate / regenerate` ([job 162799768698](https://github.com/kixel-ai/rind/actions/runs/52610584145/job/162799768698)) in `nix develop .#regenerate --command admin/regenerate` (`.github/workflows/regenerate.yml:35-36`) when `admin/regenerate:72` ran `admin/import-sail`:

- PR [#3131](https://github.com/kixel-ai/rind/pull/3131) (`f01f40c93`) edited `admin/sail-snapshot:44-46` (passing `copy_function=shutil.copyfile` to `shutil.copytree` so `prepare()` can rewrite copies of read-only cached upstream files) without re-exporting `admin/sail/provenance` (`admin/sail/provenance:1-5`).
- `admin/import-sail:499-514` hashes the entire text of `admin/sail-snapshot` into `recipe SHA256`, leaving `recipe SHA256` stale: live `920147cb35235ff02c1d794fb976abdfb5b1b531b8cb74ff76aae122b98d46a4` vs committed `f5e77dd274eb9ea06b0017517ea816562eeeba08b3004a3aad441b1fc59d2533` (`admin/sail/provenance:4`), while `Armv9.lean.txt SHA256` stayed unchanged at `8bec10bdb2510993d253e28306282e823739f2cc0c86f78d16ea0d08d8f1f9c6` (`admin/sail/provenance:5`).
- Record `quest pr caused-by` against PR [#3131](https://github.com/kixel-ai/rind/pull/3131) (`f01f40c93`), which introduced the stale `admin/sail/provenance`.

### Other failed or cancelled jobs in nightly run 52610584145 (out of scope here)

- `check / Check` ([job 162799769195](https://github.com/kixel-ai/rind/actions/runs/52610584145/job/162799769195), `site` replay-failure timeout): already fixed on `main` by PR [#3212](https://github.com/kixel-ai/rind/pull/3212) (`1d43d9c66`).
- `prove / lean` ([job 162799770351](https://github.com/kixel-ai/rind/actions/runs/52610584145/job/162799770351), `cancelled` at 360m on `azure-x64-kixel-ai-public-async-3` with hardcoded pre-[#3132](https://github.com/kixel-ai/rind/pull/3132) `LEAN_NUM_THREADS=3` / `RIND_PROVE_BUILD_THREADS=4` at `.github/workflows/prove.yml:593-594` after [#3087](https://github.com/kixel-ai/rind/pull/3087) invalidated `kernel-replay` verdicts, followed by [#3193](https://github.com/kixel-ai/rind/pull/3193) editing `admin/kernel-replay.lean`, hashed into the replay seed at `admin/kernel-replay-cache.py:31`): tracked in [proof-speed](/quest/m0/proof-speed/README.md) and in-flight proof-speed quests/PRs ([#3139](https://github.com/kixel-ai/rind/pull/3139), [#3199](https://github.com/kixel-ai/rind/pull/3199), [#3183](https://github.com/kixel-ai/rind/pull/3183), [#3126](https://github.com/kixel-ai/rind/pull/3126)).
- `promote / __promote__ / prepare` ([job 162995217349](https://github.com/kixel-ai/rind/actions/runs/52610584145/job/162995217349), `Incomplete nightly evidence`): purely downstream of `prove / lean`.

### Implementation steps

Invariants: never hand-edit `admin/sail/provenance`, never loosen `admin/import-sail:499-514` (`--write` without `--capture` must keep refusing to rewrite `admin/sail/provenance` per `AGENTS.md`), never let `admin/audit fix` rewrite `admin/sail/provenance`, and leave `admin/lean_foundations.py` untouched.

1. **Add an offline PR-tier Sail provenance drift check in `admin/audit` (`just ci`):**
   - Factor a single source of truth out of `admin/import-sail:499-514`: promote `"43bb1dc80f71c9bdbe39f1b9dfc7c4c757b5cb066fa85890ad38210e5fbe00e4"` to `INPUTS_SHA256` and extract `expected_provenance(root=ROOT, source=INPUTS_SHA256, raw=None)` **outside** `helpers = (mask, disjoint, groups, clauses, prepare, definitions, capture)` so `recipe SHA256` stays identical and `admin/import-sail`'s `main()` calls the same helper while preserving `check_files(..., args.write and args.capture)`.
   - In `admin/audit`, add a read-only `sail_provenance_errors(root=ROOT)` check run from `admin/audit check` alongside `bindgen_syn_errors` and `docs_rs_errors` (`admin/audit:665-668`; never run in `admin/audit fix`). Load `root / "admin/import-sail"` via `importlib.machinery.SourceFileLoader` with `sys.dont_write_bytecode = True` (matching `load_bench_report()` at `admin/audit:224-233`, calling `linecache.checkcache()` so temporary fixtures never read stale source), compute `expected_provenance(root=root)` offline from `admin/sail-snapshot`, `admin/import-sail`, and `admin/sail/Armv9.lean.txt` with zero network access, and compare byte-for-byte against `root / "admin/sail/provenance"`. On missing files or any field drift (`sail-arm`, `Sail`, `inputs SHA256`, `recipe SHA256`, or `Armv9.lean.txt SHA256`), fail closed with an error directing the caller to re-export on Linux AArch64 via `admin/upstream sail-arm && admin/sail-snapshot <sail-Linux-aarch64.tar.gz> --write`.
   - Update `quest.toml`: `[tests.audit]` (`tier = "pr"`, `quest.toml:204-237`) and `[tests.audit-test]` (`tier = "pr"`, `quest.toml:241-252`) already include `"admin/import-*"` and `"admin/sail-snapshot"` (`quest.toml:226-227,246`), so edits to either script already run both tasks in `just check`, `just ci`, and the merge queue; add `"admin/sail/"` (matching `[tests.license]` at `quest.toml:611`) to `[tests.audit]` `inputs` and `[tests.audit-test]` `paths` so Quest's task cache keys on `admin/sail/provenance` and `admin/sail/Armv9.lean.txt` and direct edits to `admin/sail/*` also trigger both tasks.
   - Extend `admin/audit-test` with offline tests verifying: (a) the committed tree passes with zero network access, and (b) negative tests in temporary directories proving that mutating `admin/sail-snapshot`, a `helpers` function or `PILOT` entry in `admin/import-sail`, `admin/sail/Armv9.lean.txt`, or `admin/sail/provenance` (including a mutated `recipe SHA256` or missing provenance) fails closed (per `AGENTS.md`). Extend `sh/test_affected.py` (`test_self_tests`, `sh/test_affected.py:93-97`) to assert `admin/sail-snapshot`, `admin/import-sail`, `admin/sail/provenance`, and `admin/sail/Armv9.lean.txt` all reach `audit` and `audit-test`.
2. **Re-export `admin/sail/provenance` on Linux AArch64 (`azure-arm`) using the pinned Sail 0.20.3 archive:**
   - On `azure-arm`, download `sail-Linux-aarch64.tar.gz` from `https://github.com/rems-project/sail/releases/tag/0.20.3-binary` into `.tmp/` (`admin/sail-snapshot:25-26` checks archive SHA-256 `bdb1d68ca6b3a9eb74c409e42e54f71e77418debe3376dabdaabf3b6cd2bcf2d` and Sail rev `60695b1ea377048f0adc39c62671cd099b2ed9f6`; provide `libgmp.so.10` via `nix shell nixpkgs#gmp` / `LD_LIBRARY_PATH` if needed on NixOS).
   - Run `admin/upstream sail-arm` and `admin/sail-snapshot .tmp/sail-Linux-aarch64.tar.gz --write` (`admin/sail-snapshot:8-9,53-54`).
   - Confirm `git diff admin/sail/Armv9.lean.txt` and `git diff proofs/verified-garbage/ArmPilot/Generated/` are empty, `admin/lean_foundations.py` is untouched, and only `admin/sail/provenance:4` changes (`recipe SHA256` becomes `920147cb35235ff02c1d794fb976abdfb5b1b531b8cb74ff76aae122b98d46a4`).
3. **Run full `admin/regenerate` and fix any hidden drift:**
   - Run the **full** `nix develop .#regenerate --command admin/regenerate` (i.e. `just regenerate`, **not** `--only sail-arm`): `admin/regenerate:72` aborted on `sail-arm` before checking the remaining 9 upstreams (`s2n-bignum`, `aws-lc`, `aws-lc-verification`, `boringssl`, `openssl`, `hacl-star`, `verified-garbage`, `fiat-crypto`, `mlkem-native`) and the `p256`/`p384`/`p521` precomp tables (`admin/regenerate:26,74-190`).
   - Fix any hidden drift uncovered in those remaining upstreams or precomp generators so full `admin/regenerate` passes cleanly.
4. **Validate:**
   - Run `python3 admin/audit check`, `python3 admin/audit-test`, `python3 sh/test_affected.py`, full `nix develop .#regenerate --command admin/regenerate`, `just ci`, and `CHECK_QUEUE=1 just ci-select origin/main` (confirming `audit`, `audit-test`, `license`, and `shell` run for the PR).

## Closes

- [#3209](https://github.com/kixel-ai/rind/issues/3209)

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - tracks nightly run 52610584145's `prove / lean` 360m timeout
- [Tighten Lean host-slot admission and memory caps](/quest/m0/proof-speed/tighten-lean-slot-admission-and-lifetime.md) - calibrates stock Lean build/replay memory formulas from post-#3132 measurements
- [Pin slean and run hybrid slean builds with stock Lean replay](/quest/m0/proof-speed/slean-hybrid-builds.md) - cuts cold Lean elaboration time on `prove / lean`
- [Verify scheduled replay and stable promotion for rind 0.6.0](/quest/m0/unwedge-rind-0-6-0-release.md) - waits on a clean scheduled nightly run before shipping 0.6.0
- [Check Sail's output in CI and let exactly seven CPU-state definitions be signed](/quest/m1/foundations/sail-ci-drift-and-signable-cpu-state.md) - future full-model Sail CI drift check once #2779 lands
