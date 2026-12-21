module

public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.LeafCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumFinish
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortCT
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumKeys
public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumBody
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumFinish
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumLayout
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.FragmentCT
meta import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather.Medium
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase

/-! Constant-time composition of the bounded two-batch gather. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid

open VG VG.AArch64 VG.Impl.AesGcm.AArch64.DirectGather
open VG.Proof.AesGcm.AArch64.Gather

private theorem loopPub {a b u v : State} {ea : List Region} (la : BoundedLay a ea) {eb : List Region} (lb : BoundedLay b eb)
    (pub : gatherPub a b) (hu : Header a u) (hv : Header b v) (cu : Cursors a u) (cv : Cursors b v) :
    Fragment.LoopPub u v := by
  have bytes := descriptorBytes_agree la pub cu.ds cu.n (hu.toLocalMem.agree la.bds) (hv.toLocalMem.agree lb.bds)
  obtain ⟨_,_,_,_,_,_,q6,q7,qsp,_,d,len,_,_⟩ := pub
  have w : base a = base b := by simp only [base,qsp]
  have bl : blocks a = blocks b := by simp only [blocks,L,len]
  refine ⟨hu.sp.trans (w.trans hv.sp.symm),cu.ds.trans (q6.trans cv.ds.symm),
    congrArg BitVec.toNat (cu.n.trans (q7.trans cv.n.symm)),?_,cu.d.trans (d.trans cv.d.symm),?_,bytes⟩
  · rw [cu.key,cv.key,w]
  · rw [cu.auth,cv.auth,textOff,textOff,bl,w]

end VG.Proof.AesGcm.AArch64.DirectGather.Mid
