module

public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.FragmentLoop
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.LoopCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.FragmentLoop

/-! Equal descriptor metadata determines the entire address and branch trace
of both ciphertext outputs, independently of plaintext and key bytes. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Fragment

open VG VG.AArch64 VG.Impl.AesGcm.AArch64.DirectGather
open VG.Proof.AesGcm.AArch64 (rel_taint rel_seq rel_ite TT Eq2)

/-- The public addresses, lengths and descriptor bytes on entry. -/
structure LoopPub (s t : State) : Prop where
  sp : s.sp = t.sp
  desc : ds s = ds t
  cnt : num s = num t
  key : s.gpr .x1 = t.gpr .x1
  dst : s.gpr .x2 = t.gpr .x2
  auth : s.gpr .x3 = t.gpr .x3
  bytes : ∀ j < 16*num s, s.mem (off (ds s) j) = t.mem (off (ds s) j)

end VG.Proof.AesGcm.AArch64.DirectGather.Fragment
