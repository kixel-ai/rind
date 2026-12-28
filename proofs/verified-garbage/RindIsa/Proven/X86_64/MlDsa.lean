module
public import RindIsa.X86_64.MlDsa
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

/-- Table prefixes passed by address to inline blocks, without a relocation. -/
structure InlineStatic where
  staticPath : String
  words : List (BitVec 32)

def inlineStatics : List InlineStatic :=
  [{ staticPath := "rind::low::x86_64::mldsa::POINTWISE_QDATA",
     words := List.replicate 8 58728449 ++ List.replicate 8 8380417 },
   { staticPath := "rind::low::x86_64::mldsa::qdata::QDATA",
     words := List.replicate 8 8380417 ++ List.replicate 8 58728449 }]

def blocks.MlDsa : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::mldsa_ntt::mldsa_ntt", MlDsa.ntt),
   ("rind::low::x86_64::mldsa_intt::mldsa_intt", MlDsa.intt),
   ("rind::low::x86_64::mldsa_reduce::mldsa_reduce", MlDsa.reduce),
   ("rind::low::x86_64::mldsa_pointwise::mldsa_pointwise", MlDsa.pointwise),
   ("rind::low::x86_64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4", MlDsa.pointwiseAcc 4),
   ("rind::low::x86_64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5", MlDsa.pointwiseAcc 5),
   ("rind::low::x86_64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7", MlDsa.pointwiseAcc 7)]

end Rind.X86_64
