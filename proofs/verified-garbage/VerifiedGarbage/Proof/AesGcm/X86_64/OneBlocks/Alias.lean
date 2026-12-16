module

public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.OpenSplit.Seal
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Call
import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.TCB.X86_64.Residue
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.Proof.Framework.X86_64.Depth
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChecks
public import VerifiedGarbage.Impl.AesGcm.X86_64

/-! # Passing an equal destination to the two-pointer seal block helper

The caller sets r10 to the source before calling the shared leaf. Its proof
can use the in-place contract for the leaf preceded by the same move. These
two executions have the same state and the same leakage trace. -/

@[expose] public section
namespace VG.Proof.AesGcm.X86_64.OneBlocks
open VG.X86_64

def aliasState (s : State) : State := s.setReg .r10 (s.gpr .r8)

open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open BlocksTo

def aliasReadState (M : CtxMode) (s : State) : State :=
  (aliasState s).withRegions [kR M s,srcR s,aR s true] s.wr

theorem alias_pre (M : CtxMode) (s : State) (h : Proof.AesGcm.blocksPreM M s)
    : BT M (aliasReadState M s) true true := by
  obtain ⟨rd,wr,kc,ky,kd,ks,cy,cd,cs,ca,yd,ys,ya,ds,da,sa,tc,ty,td,ts,bk,bc,by',bd,bs,
    wk,wc,wy,wd,ws,wsp,rounds,ok⟩ := h
  exact ⟨rfl,wr,trivial,kc,ky,kd,ks,cy,cd,cd,cs,ca,yd,yd,ys,ya,Or.inl rfl,ds,ds,da,sa,
    tc,ty,td,ts,bk,bc,by',bd,bd,bs,wk,wc,wy,wd,wd,ws,trivial,wsp,rounds,ok⟩

end VG.Proof.AesGcm.X86_64.OneBlocks
