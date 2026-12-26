module
import Rind.Program
public import Rind.Leakage
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Proof.Sha512.AArch64.Compress
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all VerifiedGarbage.Proof.Sha512.AArch64.Sha3Backend
public section

/-!
VG's checked assembly leakage contract. `Rind.VgAudit` binds the program
to vg-print and supplies the constant-time proof from its backend.
The state and blocks are secret. The block count is public.
This result covers the assembly alone.
-/

namespace rind.aarch64

open VG rind.leakage

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

@[expose] noncomputable def sha512CompressProgram :=
  specialize_program% Impl.Sha512.AArch64.Sha3.compress

@[expose] def sha512CompressInputs : Inputs AArch64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .x0, 64⟩
    let blocks : Region := ⟨s.gpr .x1, 128 * (s.gpr .x2).toNat⟩
    let scratch : Region := ⟨s.gpr .x3, Impl.Sha512.AArch64.scratchBytes⟩
    s.rd = [blocks] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ blocks.Disjoint state ∧ blocks.Disjoint scratch
  pub s₁ s₂ :=
    s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧
    s₁.gpr .x2 = s₂.gpr .x2 ∧ s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp

theorem vg_sha512_compress_sha512_ct :
    ConstantTime AArch64.isa sha512CompressInputs.pre
      sha512CompressInputs.pub sha512CompressProgram :=
  rind.vg.aarch64.vg_sha512_compress_sha512.ct

theorem vg_sha512_compress_sha512_ct.witness : hypotheses_of% vg_sha512_compress_sha512_ct :=
  rind.vg.aarch64.vg_sha512_compress_sha512.paired (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    Proof.Sha512.AArch64.Sha3.backend.verified.2.2

end rind.aarch64
