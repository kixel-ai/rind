module

public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumLayout
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumFinish
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.MediumKeys
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Cmac.Stream
import VerifiedGarbage.Proof.Gcm.Short
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith

/-! Compose the CTR call and direct fragment encryption inside the bounded gather frame. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Mid
open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather VG.Impl.AesGcm.AArch64.DirectGather
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt inc32 zeros)
open VG.AArch64.Scrub

theorem keyCipherAt {o s : State} (rounds : VG.Proof.AesGcm.AArch64.rounds (o.gpr .x1))
    (sk : (scratch o).Disjoint (kR .plain o)) (h : LocalMem o s) :
    ciphOf s.mem (K o) (o.gpr .x1).toNat = shortCipher o := by
  let n := (o.gpr .x1).toNat
  have small : n ≤ 14 := by rcases rounds with e|e|e <;> simp only [n,e] <;> decide
  have sub : (⟨K o,16*(n+1)⟩ : Region).Sub (kR .plain o) := Region.sub_prefix (by change 16*(n+1) ≤ 256; omega)
  unfold ciphOf
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    (sk.symm.sub_left sub)) (by change 16*(n+1) ≤ 2^64; omega)]
  rfl

theorem keyNonceAt {o s : State} {len : Nat} (sn : (scratch o).Disjoint (nR o))
    (iv : NL o = 12) (h : Header o s len) :
    Counters.jZero s = shortJ0 o := by
  unfold Counters.jZero Counters.nonce shortJ0
  rw [h.x23,Proof.Gcm.j0_12 _ (by rw [Proof.Cmac.bytesAt_length,iv]),← iv]
  rw [bytesAt_frame h.frame (by simpa only [List.mem_singleton,forall_eq] using
    sn.symm) (Nat.le_of_lt (o.gpr .x3).isLt)]

end VG.Proof.AesGcm.AArch64.DirectGather.Mid
