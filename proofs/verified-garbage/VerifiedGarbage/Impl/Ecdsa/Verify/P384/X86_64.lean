module

public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.Joint
public import VerifiedGarbage.Impl.P384.X86_64.Joint

/-! # ECDSA verification over P-384 on x86-64: six-word field elements and scalars

By the public joint method (`Cfg.jointVerifyWith`), with the accumulator doubled
in place (`jointDouble`), by calls of the same leaf doubler as ECDH, and the loop
over the scalars' digits a function that the variants in vectors call too
(`windowP384`). -/

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P384.X86_64 VG.Impl.Weierstrass.X86_64

/-- `vg_p384_joint`, the loop over the scalars' digits (`Joint.window`): a function of
the baseline verification, which its AVX512_IFMA and AVX2 variants call too, where
their vectors leave `Z` zero. -/
def windowP384 : Prog isa :=
  .call "vg_p384_joint" (Joint.window publicJoint (.call "vg_p384_double_in" (jointDouble publicJoint.K)))

/-- `vg_ecdsa_p384_verify`: the digits' loop a call of `vg_p384_joint` (`windowP384`). -/
def jointVerifyP384 : Prog isa :=
  Cfg.jointVerifyWith p384v (.seq (Joint.prep publicJoint (p384v.sl U) (p384v.sl V)) windowP384)

end VG.Impl.Ecdsa.Verify.X86_64
