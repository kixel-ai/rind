# [M] Promote vartime and prove-bytes to PR/queue gates and tighten --routine

## Goal

Stop fast, deterministic assembly and constant-time regressions from passing PR/merge-queue CI and breaking the 5-hour nightly (as happened in nightly `#52831471149`, where every heavy job including `prove / lean` passed and only `vartime` from [PR #3196](https://github.com/kixel-ai/rind/pull/3196) and `prove / bytes` from [PR #3147](https://github.com/kixel-ai/rind/pull/3147) failed):

1. Promote `[tests.vartime]` (`quest.toml:784`) from `tier = "nightly"` to `tier = "pr"` (reusing its existing `cache = true` and cached `devShells.ct-vartime`).
2. Add a scoped PR/merge-queue `prove-bytes` gate (running `admin/prove-bytes`, `admin/apple-bytes`, `admin/hol-axioms`, and `admin/test-hol-axioms`) triggered whenever assembly, importers, `ALGORITHMS.md`, `thirdparty/s2n-bignum/`, or `admin/{prove-bytes,apple-bytes,hol-axioms}*` change.
3. Fix `admin/prove_lib/bytes.py:107-119` so `admin/prove bytes --routine <r>` never silently skips `hol_axioms.check` for the selected routine.

Non-goals: running full `prove / lean` or `prove / hol-light` in PR CI (scoped Lean gating is owned by [queue-scoped-lean-gate](/quest/m0/proof-speed/queue-scoped-lean-gate.md)), weakening `vartime` or `prove-bytes` checks, or moving untrusted fork PR code onto self-hosted runners.

## Plan

Decided 2026-12-30 (maintainer, `/quest-plan` 24h PR audit): ✅ promote scoped `vartime` and `prove-bytes` (including `hol-axioms`) to PR/queue tier and stop `admin/prove bytes --routine` from silently skipping `hol-axioms` (rejected: promoting `vartime` only; keeping both nightly-only). Why: six consecutive nightly runs failed, blocking `promote` and `0.6.0`; in `#52831471149`, `prove / bytes` took only `1m 58s` and `vartime` already shares `devShells.ct-vartime` with PR-tier `[tests.win64-stack]`, yet neither ran before merge.

Implementation steps:

1. **Promote `[tests.vartime]` to `tier = "pr"`:**
   - Change `[tests.vartime]` in `quest.toml:784-806` from `tier = "nightly"` to `tier = "pr"` (keeping `cache = true` and its existing path/input closure).
   - Verify `sh/test_affected.py` and `just ci` / `CHECK_QUEUE=1` select `vartime` when `admin/ct-vartime.toml` or `rind/src/` changes and skip it on unrelated docs/quest/site edits. Measure wall time on a warm queue build (`mbx` + cached `devShells.ct-vartime`) and record it in the PR body.
2. **Add a scoped queue `prove-bytes` gate on `linux-aarch64` with bounded cold-cache handling:**
   - Add `[tests.prove-bytes]` with **`tier = "pr"`** in `quest.toml` + `sh/tasks/prove-bytes.sh`, with `paths` derived from **everything `bytes.job()` covers**: `bytes.INPUTS` (`admin/prove_lib/bytes.py:19-32`), `keys.COMMON` (`admin/prove`, `admin/memory-budget`, `thirdparty/s2n-bignum/`, `.github/actions/nix`, `.github/actions/prove`), `closure("bytes")` (`admin/prove_lib/*.py`), `ALGORITHMS.md`, `Cargo.lock`, `flake.nix`, and `flake.lock`. Invoke `admin/prove bytes` via `sh/subshell.sh` (not `sh/prove.sh`, which exits `2` inside `quest gate`), keeping `cache = false` unless every external upstream input is pinned and traced.
   - **Match `main`'s statement-cache architecture (`aarch64-linux`):** on `main`, `prove.yml`'s `bytes` job runs on `public-async-arm64` (`.github/workflows/prove.yml:257`) and saves `aarch64-linux` HOL Light statement archives (`hol-axioms`); per `prove.yml:243-244`, those archives never match on an `x86_64` runner because printer keys hash the system-specific `hol-light` shell derivation (`admin/prove_lib/hol_axioms.py:67`, `admin/prove_lib/keys.py:85-87`). Therefore run `prove-bytes` in `queue-build.yml`'s `linux-aarch64` job (`public-linux-arm64`, adding `prove-bytes` to `CHECK_MODULES` and restoring read-only `main` `hol-axioms` caches there), and have `queue-build.yml`'s x86_64 `build` job skip `prove-bytes` explicitly (adding skip support to `sh/ci.sh` in queue mode—e.g., matching `sh/tasks/lib.sh:221-231`'s leading `-` exclusion syntax—so `CHECK_QUEUE=1` still selects `tier = "pr"` in `linux-aarch64` while x86_64 `build` does not run a cold duplicate). Also ensure `queue-build.yml`'s `needs_mbx` / checkout / cache setup covers `prove-bytes` when selected.
   - **Bound cold printer-key misses (queue and local `just ci`):** measure both warm (statement-cache hit on `public-linux-arm64`, expected ~2 min) and cold (statement-cache miss, e.g., when `thirdparty/s2n-bignum/` or the `hol-light` devShell changes, ~34–50 min uncached per `prove.yml:250-253`). If a measured cold run does not fit comfortably inside `queue-build.yml`'s 60-minute budget alongside `rs` and `abi-check`, fail fast on a cold printer-key miss unless a passing `prove.yml -f jobs=bytes` run already covers the PR head's inputs (mirroring [queue-scoped-lean-gate](/quest/m0/proof-speed/queue-scoped-lean-gate.md)'s exit-2 handoff pattern), without weakening checks or skipping `admin/apple-bytes` / `hol_axioms.check`. Apply the same fail-fast behavior on local non-queue `just ci` runs when the host's printer cache is cold (directing callers to `just prove-bytes` or `prove.yml -f jobs=bytes`) so a local x86_64 `just ci` never stalls for 35–50 minutes printing statements unexpectedly.
   - Update `sh/test_affected.py` to assert `TASKS["prove-bytes"]["tier"] == "pr"` and `TASKS["vartime"]["tier"] == "pr"` (matching `artifact-cache` and `vg-traces`), and assert that edits to `rind/src/low/`, `admin/parse-asm/`, `ALGORITHMS.md`, `thirdparty/s2n-bignum/`, `admin/prove_lib/hol_axioms.py`, and `admin/test-hol-axioms` all select `prove-bytes` (and update `CONTRIBUTING.md` to document that `vartime` and `prove-bytes` gate merges when their paths change).
3. **Stop `admin/prove bytes --routine <r>` from silently skipping `hol-axioms`:**
   - In `admin/prove_lib/bytes.py:107-119`, when `options.routine` is set, do not return early before checking the routine's HOL Light wrapper invariants (`admin/hol-axioms` frame, restore bytes, and code-range bounds, which catch overruns like `#3147`'s `curve25519_x25519base_alt` `0x2f51` vs `0x2f4d`). Because a cold `hol_axioms.check` printer miss takes tens of minutes, check the selected routine against cached statements (fast pure-Python comparison) when its printer cache hits, and if the printer cache is cold either run only the single affected printer (if measured fast) or warn/fail clearly directing the caller to run full `admin/prove bytes` instead of printing a misleading green pass.
   - Add a negative test in `admin/prove-lib-test` (or `admin/prove-bytes-test`) proving `admin/prove bytes --routine <r>` fails when the selected routine violates `hol-axioms` (e.g., code-range overrun or missing restore bytes).
4. **Verify:**
   - Run `python3 -m unittest sh/test_affected.py`, `admin/prove-lib-test`, `admin/ct-vartime-test`, `admin/prove bytes --routine curve25519_x25519base`, full `just prove-bytes`, and `CHECK_QUEUE=1 quest gate just ci origin/main`.

## Hosts

- linux - runs `admin/ct-vartime`, `just prove-bytes`, and queue-tier checks
- aarch64 - measures warm/cold `prove-bytes` and `hol-axioms` statement-cache hits matching `public-linux-arm64` / `public-async-arm64`
- x86_64 - verifies `admin/ct-vartime` and `admin/prove bytes --routine` locally

## Related

- [Revert the remaining flat naked_asm! spike routines from PR #3147](/quest/m0/revert-flat-naked-asm-spike.md) - removes the remaining dual-format flat-asm paths (`#3230` already restored green `prove-bytes` on `main`)
- [Gate merge queue on scoped Lean proofs (just prove lean --changed)](/quest/m0/proof-speed/queue-scoped-lean-gate.md) - sibling merge-queue proof gate
- [Un-vendor thirdparty/s2n-bignum into admin/upstream plus a minimal patch overlay](/quest/m0/scope-diet/unvendor-s2n-bignum.md) - shares `admin/upstream` caching for `prove-bytes`
