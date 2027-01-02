# Speed up CI, caching, and merge-queue tail latency

## Goal

Cut CI runner-hours, `public-async` queue waits, GitHub Actions cache quota pressure, local Rust/asm inner-loop rebuilds, and merge-queue tail latency across `prove.yml`, `release.yml`, `check.yml`, `queue-build.yml`, `build.yml`, `sanitizers.yml`, `lints.yml`, `miri.yml`, `nix-cache.yml`, `site-deploy.yml`, `x86-cpu.yml`, `quest.toml`, `admin/test-scope.toml`, `justfile`, `sh/dispatch.sh`, and `rind/src/low/mod.rs` without weakening verification soundness, test coverage, or `ci.md` runner trust boundaries.

Non-goals: duplicating completed scheduled-workflow cleanup or `quest/m0/proof-speed/*`; moving untrusted PR or fork code onto self-hosted runners or trusted write caches; editing other repositories (`kixel-ai/quest#2466` tracks per-crate Cargo task-cache changes).

## Plan

Most quests in this group are independent and can land in parallel.

Decided 2027-01-01 (Maintainer, `/quest-plan` root-causes & physics-limits audit): ✅ treat the in-flight `sh/subshell.sh` Nix dev-shell env cache stopgap (`#3325`) as a temporary bridge with an explicit deletion trigger tracked by [retire-proof-caches-and-caps](/quest/m0/proof-speed/retire-proof-caches-and-caps.md), reject new cache/cap/workaround quests (dropping the lightweight Lean cgroup slot profile from `cache-subshell-env-and-dedup-local-check.md` and `--fast` skip-replay from `cut-local-prove-cpu-burn-and-verdict-reruns.md`), and fix root causes directly (measuring and reducing uncached shell startup, shrinking proof/replay runtime, and cutting duplicate CI tasks) instead of stacking caches on slow paths.

## Related

- [proof-speed](/quest/m0/proof-speed/README.md) - complementary Lean proof build and kernel-replay speedups
- [retire-proof-caches-and-caps](/quest/m0/proof-speed/retire-proof-caches-and-caps.md) - deletion trigger for retiring temporary cache/cap crutches once root-cause fixes make builds and proofs fast
- [release-gate](/quest/m0/release-gate.md) - replaces `prove.yml` push and `release.yml` stopgaps on cutover
