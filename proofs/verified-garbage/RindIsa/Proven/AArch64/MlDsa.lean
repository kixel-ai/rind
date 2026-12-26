module
public import RindIsa.AArch64.MlDsa
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def blocks.MlDsa : List (String × VG.Prog isa) :=
  [("rind::low::aarch64::mldsa_pointwise_acc_l4::mldsa_pointwise_acc_l4", MlDsa.pointwiseAcc 4),
   ("rind::low::aarch64::mldsa_pointwise_acc_l5::mldsa_pointwise_acc_l5", MlDsa.pointwiseAcc 5),
   ("rind::low::aarch64::mldsa_pointwise_acc_l7::mldsa_pointwise_acc_l7", MlDsa.pointwiseAcc 7)]

end Rind.AArch64
