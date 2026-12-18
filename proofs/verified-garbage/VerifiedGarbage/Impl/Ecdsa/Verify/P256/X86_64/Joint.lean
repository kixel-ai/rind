module

public import VerifiedGarbage.Impl.Weierstrass.X86_64.PointOps
public import VerifiedGarbage.Impl.Ecdsa.Verify.X86_64.Joint
public import VerifiedGarbage.Impl.P256.X86_64.Joint

@[expose] public section

namespace VG.Impl.Ecdsa.Verify.X86_64
open VG.X86_64 VG.Impl.P256.X86_64 VG.Impl.Ecdsa.X86_64 VG.Impl.Weierstrass.X86_64

/-- The doubling of the end of the additions, its products calls of the function
ECDH and the comb also call: it runs only for equal points. -/
def tailDouble (K : VG.Impl.Weierstrass.WinCfg) : Prog isa :=
  fprogB (coldMod "vg_p256_mul_p" K.M) (Impl.Weierstrass.dblJMul K.S K.R K.D)

/-- The cached and affine additions share their original ending, in one leaf. -/
def jointVerifyP256 : Prog isa :=
  Cfg.jointVerify p256v publicJoint (jointDouble publicJoint.K)
    (.call "vg_p256_jac_add_tail" (PointOps.tailBody publicJoint.K publicJoint.dbl (tailDouble publicJoint.K)))

/-- The loop over the scalars' digits (`Joint.window`) with BMI2 and ADX, its additions sharing their
ending: a call of the function that the AVX512_IFMA variant shares. -/
def windowP256Adx : Prog isa :=
  .call "vg_p256_joint_adx" (Joint.window publicJointAdx (jointDouble publicJointAdx.K)
    (.call "vg_p256_jac_add_tail_adx" (PointOps.tailBody publicJointAdx.K publicJointAdx.dbl (tailDouble publicJointAdx.K))))

def jointVerifyP256Adx : Prog isa := Cfg.jointVerifyWith p256vx 
  (.seq (Joint.prep publicJointAdx (p256vx.sl U) (p256vx.sl V)) windowP256Adx)

end VG.Impl.Ecdsa.Verify.X86_64
