module

public import VerifiedGarbage.Impl.Ecdsa.P384.X86_64
public import VerifiedGarbage.Impl.Fe48.X86_64.P384Comb

/-! # ECDSA over P-384 on x86-64 with AVX512_IFMA: `[k]G` in vectors -/

@[expose] public section

namespace VG.Impl.Ecdsa.X86_64

open VG.X86_64

/-- `vg_p384_mul_base_ifma`: the comb in vectors, between saving the
callee-saved registers in `ACC`'s slot and restoring them. -/
def mulBaseP384Ifma : Prog isa :=
  .seq (.block (p384x.mulBaseSaved.map fun p => .store { base := .rdi, disp := p.2 } p.1)) <|
  .seq (Impl.Fe48.X86_64.P384.Comb.comb p384x.MP') <|
  .block (p384x.mulBaseSaved.map fun p => .mov p.1 (.mem { base := .rdi, disp := p.2 }))

/-- A call of `vg_p384_mul_base_ifma`. -/
def callMulBaseP384Ifma : Prog isa := .call "vg_p384_mul_base_ifma" mulBaseP384Ifma

/-- `vg_ecdsa_p384_sign_ifma`. -/
def signP384Ifma : Prog isa := p384x.signBy callMulBaseP384Ifma

end VG.Impl.Ecdsa.X86_64
