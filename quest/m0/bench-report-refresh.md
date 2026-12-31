# [S] Refresh the benchmark report before rind 0.6.0

## Goal

Before the `rind` `0.6.0` release, regenerate [the report](/docs/benchmarks.md)
and the README heatmap from the final post-monomorphic/RSA `0.6.0` code on every
host in `admin/bench-report`'s `HOSTS`, populate `build_cost` so
`docs/benchmarks.md#build-cost` and the summary table have zero `[not measured]`
cells, and triage every new gap.

## Plan

Decided with the maintainer on 2026-11-09: ✅ refresh the benchmark report once before each minor release (rejected: at the end of each milestone; leaving it stale). `CONTRIBUTING.md`'s Releases section holds the `rind` 0.6.0 minor-version release PR until this refresh lands (updated from 0.7.0 per the 2026-12-27 decision in [unwedge-rind-0-6-0-release](/quest/m0/unwedge-rind-0-6-0-release.md) to publish `main` as `0.6.0` since `0.6.0` never shipped to crates.io). Carried forward from the 0.5.0 refresh ([kixel-ai/rind#1480](https://github.com/kixel-ai/rind/pull/1480)).

Amended 2026-12-31 (maintainer, `/quest-plan` release-readiness audit): ✅ promote this quest from `m5` into `m0` as a `0.6.0` release blocker, gate it on [verify-pre-1-0-api](/quest/m0/verify-pre-1-0-api.md) so the refresh measures the final post-monomorphic/RSA code shipping in `0.6.0`, and explicitly require `build_cost` to be populated in `benchmarks/data/*.json` so `docs/benchmarks.md#build-cost` is no longer empty (`"No host has measured build cost yet."`) and the summary table lists no `[not measured]` cells (rejected: leaving `bench-report-refresh` in `m5`; shipping `0.6.0` with an unmeasured `#build-cost` section).

- Run `admin/bench-report collect` for every host in `admin/bench-report`'s `HOSTS`, including both core types on `desktop`, then `admin/bench-report render --from DIR`. Review the diff for regressions and triage gaps above 10% into follow-up issues or recorded reasons in `benchmarks/gaps.toml`, which `render` requires.
- Confirm `benchmarks/data/*.json` includes populated `build_cost` data (measured via `admin/build-cost --shared` or dedicated, invoked automatically by full `admin/bench-report collect` runs), that `docs/benchmarks.md#build-cost` renders build tools and stripped binary sizes for at least one host, and that the summary table in `docs/benchmarks.md` no longer renders `[not measured]` for any library.
- Before triaging a gap or regression on any shared host, compare it with a second collection of the same commit: in the 0.5.0 refresh, `fedora`'s first run, with 16 other CPUs busy, showed VRF-P256 1.5 to 1.6× slower and three gaps that its quieter second run did not.
- Drop each `benchmarks/gaps.toml` entry that says the next refresh measures or rechecks it once this run's data shows it closed.
- Every host must give a quiet, successful result: rerun any noisy, busy, failed, or unreachable host until it does, since `render --from` preserves stale data for missing hosts.
- Settled rules (do not reopen): each host on its native path; libraries rind, aws-lc-rs, ring, RustCrypto with dalek, graviola, libcrux, BoringSSL, OpenSSL, and pyca/verified-garbage; proof marks rendered according to the active `benchmarks/verified/` and `admin/lean_foundations.py` policy on `main` (tracking PR [#3224](https://github.com/kixel-ai/rind/pull/3224)'s allowlisted-axiom + trust-base footnote model once landed); speed bar of the fastest permissively licensed source usable from Rust at symmetric sizes 32 B, 128 B, 256 B, 512 B, 1200 B, 1350 B, and 16 KB (plus 64 B and 8 KB for hashes); 1.10x threshold for `gaps.toml` triage.
- Recheck `README.md`'s opening performance claims against the new results.
- Check that ML-KEM-512, -768 and -1024 key generation, encapsulation and decapsulation and ML-DSA-44, -65 and -87 key generation, signing and verification still render the status `benchmarks/verified/` registers for each CPU.
- **Recurring rollover:** in the same PR that lands this `0.6.0` benchmark refresh, roll this quest over by deleting `quest/m0/bench-report-refresh.md` (clearing [unwedge-rind-0-6-0-release](/quest/m0/unwedge-rind-0-6-0-release.md)'s `## Required` and [release-gate](/quest/m0/release-gate.md)'s minor-version promotion check for `0.6.0`) and creating `quest/m5/bench-report-refresh.md` targeting **`0.7.0`** (the next minor release — compatible additions/fixes after `0.6.0` ship on `0.6.x` per `docs/stability.md`, no `1.0.0` planned yet), to be promoted back to `m0` when `0.7.0` prepares to release; this cadence ends once `rind` finishes its `0.x` pre-1.0 minor releases.

## Required

- [Verify rind's pre-1.0 public API surface end-to-end](/quest/m0/verify-pre-1-0-api.md) - ensures the `0.6.0` benchmark refresh measures the final post-monomorphic/RSA code actually shipping

## Related

- [Respect root cpuset partitions in admin/bench-report](/quest/m0/bench-report-cpuset-partition.md) - fixes `admin/bench-report collect --host nixos` partition cleanup
- [Gate and ship rind 0.6.0 as the settled pre-1.0 API release](/quest/m0/unwedge-rind-0-6-0-release.md) - gated on this refresh before publishing `0.6.0`
