# Speed up post-ci-diet CI, caching, and merge-queue tail latency

## Goal

Cut post-`ci-diet` CI runner-hours, `public-async` queue waits, GitHub Actions cache quota pressure, local Rust/asm inner-loop rebuilds, and merge-queue tail latency across `prove.yml`, `release.yml`, `check.yml`, `queue-build.yml`, `build.yml`, `sanitizers.yml`, `lints.yml`, `miri.yml`, `nanoda.yml`, `nix-cache.yml`, `site-deploy.yml`, `x86-cpu.yml`, `quest.toml`, `admin/test-scope.toml`, `justfile`, `sh/dispatch.sh`, and `rind/src/low/mod.rs` without weakening verification soundness, test coverage, or `ci.md` runner trust boundaries.

Non-goals: duplicating `quest/m0/ci-diet/*`, `quest/m0/scope-diet/*`, or `quest/m0/proof-speed/*`; moving untrusted PR or fork code onto self-hosted runners or trusted write caches; editing other repositories (`kixel-ai/quest#2466` tracks per-crate Cargo task-cache changes).

## Plan

Most quests in this group are independent and can land in parallel.

## Related

- [ci-diet](/quest/m0/ci-diet/README.md) - complementary scheduled CI diet
- [scope-diet](/quest/m0/scope-diet/README.md) - complementary platform, proof, and external-kernel cuts
- [proof-speed](/quest/m0/proof-speed/README.md) - complementary Lean proof build and kernel-replay speedups
- [release-gate](/quest/m0/release-gate.md) - replaces `prove.yml` push and `release.yml` stopgaps on cutover
