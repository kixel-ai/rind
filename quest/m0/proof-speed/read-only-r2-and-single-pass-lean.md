# [S] Enable read-only R2 translations, diagnose kx-async cold Lake builds, and single-pass key lean

## Goal

`admin/prove` reads public translations from `https://artifacts.kixel.quest` without requiring a writer token, `prove.yml / lean` (in non-`full`, non-`strict` modes only) and `nanoda.yml` pass that read-only URL without touching `bytes` or Sunday/strict source-only translations, `prove.yml / lean` stops repeating all 54 Charon+Aeneas translations, `rind_isa`, and `olean-audit` between `admin/prove key lean` and `admin/prove lean`, and `kx-async` preserves `proofs/.lake/packages` across checkouts after diagnosing why Dec 24's Lake build went cold despite `~/.elan`'s persistent Lake cache.

Non-goals: feeding `artifacts.kixel.quest` into `prove.yml / bytes` (which isolates `XDG_CACHE_HOME`/`XDG_CONFIG_HOME` in the workspace), Sunday `mode: full`, or release-gate `mode: strict` (which must translate from source per [proof-speed](/quest/m0/proof-speed/README.md) and [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md)); cross-host R2 Lake artifact sync before Lean 4.38 (owned by [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md)); provisioning write tokens on public or hosted runners.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` CI & proof-speed audit): ✅ keep `kx-async`'s local persistent Lake cache + add unblocked read-only R2 translations & single-pass `key lean`, leaving cross-host R2 Lake caching to [lake-on-demand-cache](/quest/m0/proof-speed/lake-on-demand-cache.md) once Lean 4.38 lands (rejected: bridging `kx-async` to R2 Lake sync before Lean 4.38; deferring all translation/Lake fixes until Lean 4.38).

Observed Dec 24 baseline (`51653317889` `prove / lean` on `kx-async`, `50664229248` `nanoda`):
- `admin/prove:965-970` exits non-zero when `$dir/url` exists without `$dir/token` (except Windows), forcing `kx-async` and hosted `nanoda`/branch dispatches to translate all 54 Charon+Aeneas units cold (`11m20s` in `key lean`, `33m24s` in hosted `nanoda`).
- `prove.yml:589-592` runs `admin/prove key lean` (`676s`), then `.github/actions/prove:59` invokes `admin/prove lean` which repeats all 54 Charon translations, `rind_isa`, and `olean-audit` (`+337s`).
- `lake build` compiled all 4,620 modules cold (`97m16s`) in run `51653317889` even though Lake's artifact cache already lives under `~/.elan` in the runner's persistent home (`proofs/README.md:41-49`) and earlier `kx-async` runs (`TESTING.md:1779-1825`) built Lake in `1m–4m` warm; `actions/checkout` also wiped `proofs/.lake/packages`, re-cloning 11 GitHub repositories every run.

Implementation guidance:
1. **Read-only R2 translation downloads (`admin/prove:948-971`, `admin/translation-cache.sh`)**:
   - Accept an `ARTIFACT_CACHE_URL` environment variable (falling back to `${XDG_CONFIG_HOME:-$HOME/.config}/artifact-cache/url`), validate HTTPS or localhost HTTP as today, and when `$dir/token` is absent (or `ARTIFACT_CACHE_URL` is set directly) run read-only (`store_token=''`) instead of exiting 1. `admin/translation-cache.sh:74` already skips `PUT` when `store_token` is empty. Keep failing loud on HTTP 5xx/corrupt downloads and invalid URLs.
   - Set `ARTIFACT_CACHE_URL: https://artifacts.kixel.quest` ONLY on:
     - `.github/workflows/nanoda.yml` (signal-only weekly external-kernel recheck), and
     - `.github/workflows/prove.yml` `lean` when `(inputs.mode || github.event_name) == 'push'` or on non-`main` branch dispatches (`inputs.mode != 'full' && inputs.mode != 'strict' && !(github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main')`).
   - Do **not** set `ARTIFACT_CACHE_URL` on `prove.yml / bytes` (preserving `.github/workflows/prove.yml:286-294` isolation for HOL Light `statements.json`), Sunday `mode: full`, or `mode: strict`, so strict/full checks always translate from source.
   - Add unit coverage in `admin/translation-cache-test` for read-only mode (fetches on cache hit, builds locally on 404 without attempting `PUT`).
2. **Single-pass `key lean` + `admin/prove lean` (`.github/workflows/prove.yml:589-605`, `.github/actions/prove/action.yml:51-69`, `admin/prove:7220-7255`)**:
   - Record a stamp tying `.tmp/prove`'s generated translations, `rind-isa`, `SimdVectors.lean`, and `lean-normalized` outputs to the exact `key lean` digest so `admin/prove lean --reuse-key` (invoked by `.github/actions/prove` when `LOOKED_UP` matches) skips re-running Charon, `rind_isa`, and the pre-Lake `olean-audit` while still asserting that the verified final key equals `LOOKED_UP`.
   - Keep uncached / `full` runs and mismatched-key runs executing the full translation step from scratch.
3. **Diagnose Dec 24's cold Lake build & preserve `proofs/.lake/packages` on `kx-async`**:
   - First determine why run `51653317889` rebuilt all 4,620 modules cold on `kx-async` when earlier runs on the same slot (`TESTING.md:1779-1825`) reused `~/.elan`'s persistent Lake cache in `1m–4m` (check `lean-toolchain` bumps, `ci-slot` home resets or `package-cache-gc.py`, `lean_deps`'s `lake clean`, and whether Lake saw `elan` on `PATH` or fell back to `~/.cache/lake`). Change `LAKE_CACHE_DIR` only if that diagnosis shows `~/.elan`'s path is what got lost or bypassed; fix the actual root cause otherwise.
   - Separately, preserve `proofs/.lake/packages` across `actions/checkout` on `self-hosted` `public-async` runners (e.g., via a slot-persistent package mirror or `actions/checkout` exclusion/link before `lean_deps`) so consecutive runs stop re-cloning 11 GitHub repositories.
4. **Verify**: Run `admin/translation-cache-test`, `just ci`, `actionlint`, `zizmor --offline .github`, and a dispatched/local `admin/prove key lean` + `admin/prove lean --reuse-key` check confirming zero duplicate Charon/Aeneas runs, read-only R2 fetches in eligible modes, and zero `ARTIFACT_CACHE_URL` leak into `bytes` or `mode: full`/`strict`.

## Hosts

- linux - exercises `admin/prove` Lean translation and Lake caching on `azure-x64` or `azure-arm`

## Related

- [Share Lake builds with on-demand lake cache get/put](/quest/m0/proof-speed/lake-on-demand-cache.md) - supersedes local-only Lake caching with cross-host R2 Lake once Lean 4.38 lands
- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - complementary replay verdict reuse
- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
