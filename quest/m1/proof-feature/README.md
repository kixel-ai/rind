# Proof-only feature and dual-path splits

## Goal

Build on `rind`'s `proof` Cargo feature, which exports only operations whose full entries in `benchmarks/verified.toml` cover every reachable CPU tier and compiles the default build's proven code unchanged: gate non-foundation fast paths (VG, LLM-written assembly proofs, and unproven optimizations) behind `#[cfg(not(feature = "proof"))]` once `admin/prove` translates the proof build, benchmark both modes side-by-side, unblocks deferred high-win speedups behind `not(feature = "proof")`, and prepares `rind` and its adapters for the `default = ["proof", ...]` cutover in [proof-default-cutover](/quest/m3/proof-default-cutover.md) once TLS 1.3 and post-quantum fallbacks are foundation-proven.

Non-goals: keeping `proof` permanently opt-in, silently falling back to non-foundation code when `proof` is enabled, adding an `unproven` escape hatch that lets unproven algorithms sneak into a `proof` build via Cargo unification, reviving <6% historically rejected micro-wins (`bn_powerx5` at 16/32 words, `bn_mul_mont_gather5`, `!adx` `ecp_nistz256`), or redefining which upstream projects qualify as foundations (tracked separately via [kixel-ai/rind#2159](https://github.com/kixel-ai/rind/issues/2159)).

## Plan

- ✅ Decided 2026-12-17 (`quest advise` on [#2167](https://github.com/kixel-ai/rind/pull/2167), under the maintainer's ruling to admit qualifying operations there): `proof` narrows only the public API in `rind/src/lib.rs`, and `admin/audit` rejects `feature = "proof"` elsewhere in `rind/src`, until `admin/prove` translates the proof build. Today's proofs are about the featureless build, and the proven SHA-3 dispatch shares its enums with the other hashes (rejected: per-path gating in `low` now; a static zero-VG link check).
- Enabling `proof` anywhere in a dependency graph unifies `rind/proof` ON across the build, deliberately failing compilation if another crate in the same binary (such as `rind-str0m` or `rind-ring`) calls an unproven algorithm — that compile failure is the intended safeguard, and the fix for needed algorithms is a foundation-`✓` fallback (Aeneas-proven portable Rust or an audited slow upstream such as HACL\*/`libcrux`).
- Once [fast-unproven-splits](/quest/m1/proof-feature/fast-unproven-splits.md) lifts that ban, every split is temporary by design: every `#[cfg(not(feature = "proof"))]` fast path must link an active foundation or proof quest (e.g., under `/quest/m1/foundations/`), and once it earns a foundation-only `✓` proof, the slower implementation is deleted and the fast path becomes the single path for both `proof` and `!proof` builds.
- `AGENTS.md` holds the `proof` policy: an operation is exported under `feature = "proof"` on a target only when full entries cover every reachable runtime CPU tier there (e.g., audited upstream assembly where supported plus an Aeneas-proven portable Rust fallback on baseline CPUs). `PROOF_OPERATIONS` in `admin/audit` lists each exported operation's theorems, and `PROOF_DEFERRED` each full entry not yet exported with why.

## Related

- [Minimize and quarantine Rind's proof foundations](/quest/m1/foundations/README.md) - grounds VG/RindIsa on `AeneasVerif/kraken`, `sail-arm`, and `microsoft/SymCrypt` so fast paths promote into `proof` (`✓`) without slow fallbacks
- [Flip proof into default features for rind and adapters](/quest/m3/proof-default-cutover.md) - promotes `proof` to a default feature once TLS 1.3 + PQ foundation fallbacks land
- [Prune vendored VG proofs to owned high-win routines](/quest/m0/proof-speed/prune-vg-proofs.md) - coordinates which VG routines stay behind `not(feature = "proof")`
- [Extract rind/src/low into a workspace crate rind-low](/quest/m0/dev-speed/extract-rind-low.md) - `rind-low` needs no `proof` feature until splits land
