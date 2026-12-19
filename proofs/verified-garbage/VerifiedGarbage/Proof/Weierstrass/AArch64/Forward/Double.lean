module
public import VerifiedGarbage.Proof.Weierstrass.AArch64.Fprog
public import VerifiedGarbage.Proof.Weierstrass.Jac
public import VerifiedGarbage.Impl.Weierstrass.JacMul

import VerifiedGarbage.Proof.Weierstrass.AArch64.JacWindowDouble
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64.Forward
open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass
open VG.Proof.Mont.AArch64 VG.Proof.Mont Spec.Weierstrass

theorem transfer_post {M : Mod} {base : Addr} {size m : Nat} [NeZero m]
    {Sl : Nat → Prop} {V W : List Nat} {E : Nat → Fin m} {s u t : State}
    (hm : t.mem=u.mem) (hk : KeepRegs (clob M.n) s t)
    (hku : ProgKeep M base W s u) (hu : Inv M base size m Sl V E u) :
    ProgKeep M base W s t ∧ Inv M base size m Sl V E t := by
  have kt : ProgKeep M base W s t :=
    ⟨hk.gpr,hk.rd,hk.wr,hk.sp,fun x hx ht => hm ▸ hku.mem x hx ht⟩
  have sx : s.gpr .x0=base := (hku.gpr _ (x0_not_clob' _)).symm.trans hu.scr.x0
  have sw : ⟨base,size⟩∈s.wr := hku.wr ▸ hu.scr.wr
  have scr : Scr s base size := ⟨sx,sw,hu.scr.nowrap,hu.scr.enc⟩
  exact ⟨kt,kt.scr scr,hm ▸ hu.mod,hu.sl,fun x hx => hm ▸ hu.lt x hx,
    fun x hx => hm ▸ hu.val x hx⟩

end VG.Proof.Weierstrass.AArch64.Forward
