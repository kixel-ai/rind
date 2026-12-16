# [M] Evaluate and adopt a formally verified external Lean kernel (con-leche / lean4lean)

## Goal

Evaluate [`leanprover/con-leche`](https://github.com/leanprover/con-leche) (external Lean 4 kernel with a formal proof of consistency) and [`digama0/lean4lean`](https://github.com/digama0/lean4lean) (Lean 4 kernel verified in Lean 4) against Rind's full Lean proof suite in `admin/prove external-kernels`, and adopt the winning verified checker—retiring Rind's custom `kixel-ai/nanoda` fork if it scales within the weekly CI time and memory budget (or running it alongside upstream `nanoda` if complementary).

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`): ✅ plan adoption of `leanprover/con-leche` / `digama0/lean4lean` as a formally verified external Lean kernel foundation, retiring our `kixel-ai/nanoda` fork (`UPSTREAM.md`) if it scales cleanly (rejected: keeping only our custom `nanoda` fork forever; dropping external verified-kernel adoption).

- Benchmark both `leanprover/con-leche` and `digama0/lean4lean` (at the revision matching `proofs/lean-toolchain`) on Rind's `admin/prove external-kernels` root groups on `azure-x64`, measuring wall time, peak RSS, stack behavior, and axiom-allowlist compatibility (`proofs/allowed-axioms.jsonl` plus `bv_decide` checks).
- Verify that the chosen checker rejects `proofs/ExternalKernelFixture.lean` and `proofs/KernelReplayFixture.lean` (planted soundness/kernel-bypass fixtures) just as `nanoda` does.
- Wire the verified checker into `flake.nix`, `admin/external-kernels`, `admin/external-kernels-test`, `.github/workflows/nanoda.yml` (renaming/updating as needed), `proofs/README.md`, `site/src/lib/foundations.ts`, and `site/src/lib/rigor.ts`.
- If the verified kernel checks every Rind root within CI limits without needing a custom fork, remove `kixel-ai/nanoda` from `flake.nix` and `UPSTREAM.md` (otherwise keep upstream `nanoda` once its stack/`Nat.succ` fix lands and document both checkers).

## Related

- [Classify proof marks from compiled Lean dependency manifests](/quest/m1/foundations/kernel-mark-classifier.md) - runs over the same compiled Lean environment and axiom allowlist
- [Quarantine Rind's proof foundations under proofs/Foundations/](/quest/m1/foundations/quarantine-layout.md) - shrinks the trusted foundation surface checked by the external kernel
