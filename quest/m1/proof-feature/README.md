# Proof-only feature and dual-path splits

## Goal

Add a `proof` Cargo feature to `rind` that restricts compilation and dispatch strictly to foundation-proven (`✓`) implementations, excludes unproven APIs and gates non-foundation fast paths (VG, LLM-written assembly proofs, and unproven optimizations) behind `#[cfg(not(feature = "proof"))]`, benchmarks both modes side-by-side, unblocks deferred high-win speedups behind `not(feature = "proof")`, and prepares `rind` and its adapters for the `default = ["proof", ...]` cutover in [proof-default-cutover](/quest/m3/proof-default-cutover.md) once TLS 1.3 and post-quantum fallbacks are foundation-proven.

Non-goals: keeping `proof` permanently opt-in, silently falling back to non-foundation code when `proof` is enabled, adding an `unproven` escape hatch that lets unproven algorithms sneak into a `proof` build via Cargo unification, reviving <6% historically rejected micro-wins (`bn_powerx5` at 16/32 words, `bn_mul_mont_gather5`, `!adx` `ecp_nistz256`), or redefining which upstream projects qualify as foundations (tracked separately via [kixel-ai/rind#2159](https://github.com/kixel-ai/rind/issues/2159)).

## Plan

- ✅ Decided 2026-12-17 (maintainer, [#2167](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)): park the `proof` feature and close [#2167](https://github.com/kixel-ai/rind/pull/2167) unmerged. As it stood, it would export only SHA-3, on aarch64 and portable targets, while adding upkeep on four backends and a public Cargo feature that becomes semver once released. Its purpose, proof builds choosing slower proven code over fast unproven code, needs `admin/prove` to translate the proof build first, and the ✓/? marks are already public on `/rigor#foundations` and in `benchmarks/verified.toml`. Resume per `## Waiting`.
  - ✅ Confirmed for the resume: the export-only design, where `proof` narrows the public API in `rind/src/lib.rs` and compiles every file unchanged. Gating fast paths in `rind/src/low/` makes the proof build diverge, so it waits for that build's translation and is replanned then.
  - The closed branch `quest/m1/proof-feature/feature-and-gates` holds the prior work (feature plumbing, `lib.rs` export gates, `admin/audit` checks, and CI tasks). Merge `main` into it to resume. Its `sha3_family_finish_reset` theorem and SHA-3 crosscheck landed separately in [#2211](https://github.com/kixel-ai/rind/pull/2211).
- Enabling `proof` anywhere in a dependency graph unifies `rind/proof` ON across the build, deliberately failing compilation if another crate in the same binary (such as `rind-str0m` or `rind-ring`) calls an unproven algorithm — that compile failure is the intended safeguard, and the fix for needed algorithms is a foundation-`✓` fallback (Aeneas-proven portable Rust or an audited slow upstream such as HACL\*/`libcrux`).
- Every split is temporary by design: every `#[cfg(not(feature = "proof"))]` fast path must link an active foundation or proof quest (e.g., under `/quest/m1/foundations/`), and once it earns a foundation-only `✓` proof, the slower implementation is deleted and the fast path becomes the single path for both `proof` and `!proof` builds.
- [feature-and-gates](/quest/m1/proof-feature/feature-and-gates.md) adds the `proof` policy to `AGENTS.md`, including the rule that an algorithm is exposed under `feature = "proof"` on a target only when every reachable runtime CPU tier on that target runs a foundation-`✓` implementation (e.g., audited upstream assembly where supported plus an Aeneas-proven portable Rust fallback on baseline CPUs).

## Waiting

- Rind proofs: resume once a TLS 1.3 cipher suite (its AEAD and hash) is ✓ on a tier-1 target such as x86_64 or aarch64 Linux, and `admin/prove` translates the `proof` build ([maintainer decision](https://github.com/kixel-ai/rind/pull/2167#issuecomment-7832043228)). Check that `benchmarks/verified.toml` has `full` entries for `aes128-gcm`, `aes256-gcm` or `chacha20-poly1305`, plus that suite's hash, covering every reachable CPU tier of such a target, and that `admin/prove` has a leg translating `rind` with `feature = "proof"` enabled, as it translates the Portable and Mcu builds through `RUSTFLAGS` cfgs. Every algorithm being proven is not the condition: `AGENTS.md` lets the fastest unproven paths stay.

## Related

- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - grounds VG/RindIsa on `AeneasVerif/kraken`, `sail-arm`, and `microsoft/SymCrypt` so fast paths promote into `proof` (`✓`) without slow fallbacks
- [Flip proof into default features for rind and adapters](/quest/m3/proof-default-cutover.md) - promotes `proof` to a default feature once TLS 1.3 + PQ foundation fallbacks land
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - coordinates which VG routines stay behind `not(feature = "proof")`
- [Extract rind/src/low into a workspace crate rind-low](/quest/m0/dev-speed/extract-rind-low.md) - forward `proof` to `rind-low/proof` if `rind-low` lands first
