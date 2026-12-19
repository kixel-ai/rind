module

public import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Permute
public import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Lit
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll
meta import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Permute
meta import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
meta import VerifiedGarbage.Proof.Sha3.X86_64.Zmm.Lit
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.ScrubSelAll

/-!
# Keccak-f[1600] on x86-64 with AVX-512: the variant's proofs

The permutation `vg_keccak_f1600_avx512` (`Impl/Sha3/X86_64/Zmm.lean`), with
what its callers' proofs ask of it (`Proof.Sha3.X86_64.Permutation`, and
SHA-3's cleanups' `Proof.Sha3.X86_64.Scrub.Variant`). It writes vector
registers `zmm0`–`zmm15` only, which its callers' cleanups clear at the
level `.avx`.
-/

@[expose] public section

namespace VG.Proof.Variants.Keccak.X86_64.Avx512

open VG.X86_64 VG.Proof.Sha3.X86_64

/-- The permutation, as its callers call it. -/
def callee : Impl.Sha3.X86_64.Stream.Callee where
  name := "vg_keccak_f1600_avx512"
  code := Impl.Sha3.X86_64.Zmm.permute
  suffix := "_avx512"
  vec := .avx

theorem absorb_ct : ConstantTime isa Proof.Sha3.absorbX86_64.pre Proof.Sha3.absorbX86_64.pub
    (Impl.Sha3.X86_64.Stream.absorbWith callee) := by
  exact VG.Taint.constantTime (A := taint) Stream.Absorb.τ₀
    (fun _ _ h₁ h₂ hp => Stream.Absorb.agree₀ h₁ h₂ hp) (by taint_decide)

theorem pad_ct : ConstantTime isa Proof.Sha3.padX86_64.pre Proof.Sha3.padX86_64.pub
    (Impl.Sha3.X86_64.Stream.padWith callee) := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi, .rsi, .rdx, .r8, .rsp]) ?_
    (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1, h2, h3, h4, h5⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

theorem squeeze_ct : ConstantTime isa Proof.Sha3.squeezeX86_64.pre Proof.Sha3.squeezeX86_64.pub
    (Impl.Sha3.X86_64.Stream.squeezeWith callee) := by
  exact VG.Taint.constantTime (A := taint) Stream.Squeeze.τ₀
    (fun _ _ h₁ h₂ hp => Stream.Squeeze.agree₀ h₁ h₂ hp) (by taint_decide)

def permutation : Permutation where
  callee := callee
  ok := Zmm.permute_correct
  nosp := Zmm.permute_nosp
  depth := Zmm.permute_depth
  noStack := by lit_decide
  noMx := by lit_decide
  spSafe := Code.all_of_spTest (by lit_decide)
  keepsRdi := by lit_decide
  absorbCt := absorb_ct
  padCt := pad_ct
  squeezeCt := squeeze_ct

theorem residue : Proof.Sha3.X86_64.Scrub.Residues callee [(8, 41)] := by
  taint_decide_sels

theorem sides : Proof.Sha3.X86_64.Scrub.Sides callee [(8, 41)] := by
  lit_decide

theorem side : VG.X86_64.Scrub.calleeSide callee.code callee.vec.level 0 = true := by
  lit_decide

def variant : Proof.Sha3.X86_64.Scrub.Variant where
  toPermutation := permutation
  xofFinRuns := [(8, 41)]
  residue := residue
  sides := sides
  side := side

end VG.Proof.Variants.Keccak.X86_64.Avx512
