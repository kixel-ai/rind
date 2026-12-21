module
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.BoundedSpans
public import VerifiedGarbage.Impl.AesGcm.X86_64.BoundedSeal
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.AesGcm.X86_64.Env
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.AesGcm.X86_64.Seal
import VerifiedGarbage.Proof.AesGcm.X86_64.Open
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Impl.AesGcm.X86_64.BoundedSeal

/-! Direct one-span specialization of the common bounded seal for identical buffers. -/
@[expose] public section
namespace VG.Proof.AesGcm.X86_64.Short
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Short
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
variable {M : CtxMode} {o s o' : State} {Ctx W SP Np A D : Addr} {nl al n R k : Nat}

private theorem sameArgs_ok (C : OneCtx o k Ctx W SP Np A D nl al n)
    (E : OneEntry o Ctx W SP A D n s) : WP isa (.block sameArgs) s fun t =>
      OneEntry o Ctx W SP A D n t ∧ SpanEntryArgs D D n t := by
  have d : InRegions (s.rd++s.wr) (W+200#64) 8 := in_left (in_off E.env.perm.w (by decide) (by decide))
  have l : InRegions (s.rd++s.wr) (W+208#64) 8 := in_left (in_off E.env.perm.w (by decide) (by decide))
  let t := ((s.setReg .rbx D).setReg .r10 (BitVec.ofNat 64 n)).setReg .r11 D
  refine WP.of_runBlock ⟨t,?_,?_,rfl,rfl,rfl⟩
  · unfold sameArgs t
    xrun [E.env.r15,d,l,E.dat,E.len]
  · refine OneEntry.keep C.lay E ?_ rfl rfl (Frame.refl _ _)
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end VG.Proof.AesGcm.X86_64.Short
