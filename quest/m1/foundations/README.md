# Minimize and quarantine Rind's proof foundations

## Goal

Shrink Rind's trusted proof foundations (specifications, Rust hand-models, ISA semantics, and axioms) to the smallest auditable core, quarantine every unaudited foundation under `proofs/Foundations/`, discharge `verified-garbage` (VG) models and specs onto audited foundations (`sail-arm`, `AeneasVerif/kraken`, `microsoft/SymCrypt`, and `s2n-bignum`), collapse per-routine FFI axioms, and classify `✓` vs `?` proof marks directly from compiled Lean dependency manifests.

## Plan

Decided 2026-12-16 (maintainer, `/quest-plan`):
- Rename `assumptions` to `foundations` across the site, docs, and tooling.
- ✅ HOL Light over unmodified upstream audited models (such as `s2n-bignum` and `mlkem-native`) counts as a foundation; `verified-garbage` is not a foundation unless its instruction models and specs are discharged onto audited foundations (rejected: treating VG as a foundation; treating all HOL Light proofs as unaudited).
- ✅ Non-trivial LLM-written Rust hand-models (such as `AesGcmModel` and SIMD intrinsic models), ungrounded ISA models, and unaudited axioms force `?` until thinned/eliminated or audited; trivial quote-checked Aeneas dispatch shims stay documented on `/rigor#foundations` (rejected: blocking `✓` on trivial dispatch shims; allowing large hand-models under `✓`). Vector-tested standard specs were also exempt until 2026-12-20, below.
- ✅ Hold Beneficial AI Foundation's `curve25519-dalek` proofs at `?` until externally audited (rejected: counting BAIF as an audited foundation now).
- ✅ Adopt `AeneasVerif/kraken` (Lean FRO + Google + INRIA) as Lean's x86_64 ISA foundation (using upstream `s2n-bignum`'s `x86.ml` only for concrete-byte checks or missing instructions), gate x86_64 `hol-light-to-lean` ports on that, keep AArch64-on-Sail (`ArmPilot`) moving, and run a throwaway spike for Level 2 HOL-Light-to-Lean kernel proof replay (rejected: rolling a separate Rind x86_64 ISA repo; dropping x86_64 HOL Light porting indefinitely; skipping the Level 2 spike).
- ✅ Reconcile `quest/m1/proof-feature/` (landed in #2163) with these foundation rules: keep `feature = "proof"`'s strict compile-time exclusion, align its allowed/excluded paths (BAIF held at `?`, HOL Light over unmodified upstream audited models allowed, Kraken + SymCrypt adopted, non-trivial LLM hand-models excluded), and require every `not(feature = "proof")` fast path to link an active foundation/proof quest (rejected: switching `proof` to implementation-only gating now; leaving stale conflicts in `feature-and-gates.md`).
- ✅ Plan adoption of a formally verified external Lean kernel (`leanprover/con-leche` or `digama0/lean4lean`) to replace or augment our custom `kixel-ai/nanoda` fork, note `leanprover/LNSym` in `armpilot-discharge-vg.md` as an AArch64 AES/SHA-512 cross-check, and defer ARMv7 `asl_to_sail` and `opencompl/lean-mlir` until hot-tier foundations land (rejected: keeping only forked `nanoda`; planning cold-tier/research foundations early).

Decided 2026-12-20 (maintainer, `/quest-yolo`, [rind#2375](https://github.com/kixel-ai/rind/pull/2375#issuecomment-7898367314)):
- ✅ Strict, external only: a Rind-authored spec is a foundation only when it is audited upstream or proven equal to one, as `Rind.Sha3` and `Rind.MlKem` are to SymCrypt's Lean specs and the ML-DSA NTT and rounding pieces to s2n-bignum's and mldsa-native's HOL Light. A vector-tested Rind-authored spec leaves a row `?` at best; `admin/lean_foundations.py` lists each until [spec-grounding](/quest/m2/tcb/spec-grounding/README.md) grounds it (rejected: accepting vector-tested standard specs; holding only VG-derived specs to external equivalence; counting a Rind-authored Lean port of Galois's Cryptol FIPS 204 spec as a foundation).

Children run in parallel so quarantine, kernel classification, ISA grounding, spec equivalence, FFI unification, and hand-model thinning do not serialize behind one another.
The [HOL Light replay spike](/docs/hol-light-replay.md) recommends keeping generated statement bindings.
