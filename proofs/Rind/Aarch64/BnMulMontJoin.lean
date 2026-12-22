module
public import Rind.Aarch64.BnMontSail
public import Rind.BvAxioms
-- `#bv_axioms` reads the Sail lift's `bv_decide` certificates in these modules.
import all ArmPilot.Bignum
import all ArmPilot.Branch
import all ArmPilot.Carry
import all ArmPilot.Copy
import all ArmPilot.CopyWords
import all ArmPilot.Data
import all ArmPilot.DataWords
import all ArmPilot.Encode
import all ArmPilot.FallbackWords
import all ArmPilot.Group
import all ArmPilot.GroupWords
import all ArmPilot.ImmediateWords
import all ArmPilot.Lanes
import all ArmPilot.Masks
import all ArmPilot.Mix
import all ArmPilot.MixedWords
import all ArmPilot.MontWords
import all ArmPilot.PairWords
import all ArmPilot.Permute
import all ArmPilot.Rust
import all ArmPilot.Sha
import all ArmPilot.Shift
import all ArmPilot.Simd
import all ArmPilot.Symbol
import all ArmPilot.Transfer
import all ArmPilot.TransferWords
import all ArmPilot.Vector
import all ArmPilot.VectorWords
public import VerifiedGarbage.Proof.Framework.Offset
@[expose] public section

/-! All three paths start at the same dispatch. Only the width and pointer
equality select the path. The caller supplies the largest stack frame. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn

structure Dispatch (p : Args) (s : S) : Prop where
  small : 2 ≤ p.k
  big : p.k < 2^58
  nowrap : p.k % 4 = 0 → p.x.toNat + 32 < 2^64 ∧ p.m.toNat + 32 < 2^64
  align : p.sp.toNat % 16 = 0
  stack : InRegions s.vg.wr (sqr.stack p).base (sqr.stack p).len
  output : InRegions s.vg.wr p.z (8*p.k)
  rx : InRegions (s.vg.rd ++ s.vg.wr) p.x (8*p.k)
  ry : InRegions (s.vg.rd ++ s.vg.wr) p.y (8*p.k)
  rm : InRegions (s.vg.rd ++ s.vg.wr) p.m (8*p.k)
  ri : InRegions (s.vg.rd ++ s.vg.wr) p.inv 8
  sep : (sqr.stack p).Disjoint p.dst
  sx : (sqr.stack p).Disjoint (arr p.x p.k) ∧ p.dst.Disjoint (arr p.x p.k)
  sy : (sqr.stack p).Disjoint (arr p.y p.k) ∧ p.dst.Disjoint (arr p.y p.k)
  sm : (sqr.stack p).Disjoint (arr p.m p.k) ∧ p.dst.Disjoint (arr p.m p.k)
  si : (sqr.stack p).Disjoint (arr p.inv 1) ∧ p.dst.Disjoint (arr p.inv 1)
  inverse : (val (p.n s) p.k * (p.w s).toNat + 1) % 2^64 = 0

def DispatchPre (s : S) := Dispatch (args s) s

structure DispatchPost (p : Args) (s u : S) : Prop where
  returned : Returned p s u
  memory : ∀ x, ¬(sqr.stack p).Contains x 1 → ¬p.dst.Contains x 1 → u.vg.mem x = s.vg.mem x
  result : val (p.a s) p.k * val (p.b s) p.k ≤ 2^(64*p.k) * val (p.n s) p.k →
    val (words u.vg.mem p.z) p.k = spec.holInverseMod (val (p.n s) p.k) (2^(64*p.k)) *
      (val (p.a s) p.k * val (p.b s) p.k) % val (p.n s) p.k

variable {p : Args} {s : S}

private theorem Dispatch.suffix (h : Dispatch p s) {n : Nat} (hn : n ≤ 16*p.k+128) :
    InRegions s.vg.wr (p.sp - BitVec.ofNat 64 n) n ∧
    Region.Sub ⟨p.sp - BitVec.ofNat 64 n, n⟩ (sqr.stack p) := by
  refine ⟨?_, Offset.sub_below p.sp hn (by omega)⟩
  rw [Offset.sub_ofNat_eq p.sp hn]
  exact InRegions.sub h.stack _ _ (by rw [sqr.frame_size]; omega)

private theorem Dispatch.generic (h : Dispatch p s) (hk : p.k % 4 ≠ 0) : Valid p s := by
  obtain ⟨wr, sub⟩ := h.suffix (n := 8*p.k+72) (by omega)
  exact ⟨h.small, h.big, hk, h.align, wr, h.output, h.rx, h.ry, h.rm, h.ri, h.sep.sub_left sub,
    ⟨h.sx.1.sub_left sub, h.sx.2⟩, ⟨h.sy.1.sub_left sub, h.sy.2⟩,
    ⟨h.sm.1.sub_left sub, h.sm.2⟩, ⟨h.si.1.sub_left sub, h.si.2⟩, h.inverse⟩

private theorem Dispatch.four (h : Dispatch p s) (hk : p.k % 4 = 0)
    (mul : ¬(p.k % 8 = 0 ∧ p.x = p.y)) : Valid4 p s := by
  have := h.small
  obtain ⟨wr, sub⟩ := h.suffix (n := 8*p.k+160) (by omega)
  obtain ⟨xw, mw⟩ := h.nowrap hk
  exact ⟨by omega, h.big, hk, mul, xw, mw, h.align, wr, h.output, h.rx, h.ry, h.rm, h.ri,
    h.sep.sub_left sub, ⟨h.sx.1.sub_left sub, h.sx.2⟩, ⟨h.sy.1.sub_left sub, h.sy.2⟩,
    ⟨h.sm.1.sub_left sub, h.sm.2⟩, ⟨h.si.1.sub_left sub, h.si.2⟩, h.inverse⟩

private theorem Dispatch.square (h : Dispatch (args s) s)
    (sq : (args s).k % 8 = 0 ∧ (args s).x = (args s).y) : sqr.Pre8 s := by
  have := h.small
  obtain ⟨hk, same⟩ := sq
  refine ⟨⟨⟨by omega, h.big, hk, h.align⟩, same, h.stack, h.output, h.rx, h.rm, h.ri⟩, ?_, h.inverse⟩
  constructor <;> try rw [← sqr.stack_eq]
  exact h.sep
  exact h.sm.1
  exact h.sx.1
  exact h.si.1
  exact h.sm.2

/-- The k = 4 frame fills the entire allowance. -/
private theorem entry : DispatchPre witness4 := by
  have h : Valid4 (args witness4) witness4 := pre_witness4
  exact ⟨by decide, h.big, fun _ => ⟨h.xw, h.mw⟩, h.align, h.stack, h.output, h.rx, h.ry,
    h.rm, h.ri, h.sep, h.sx, h.sy, h.sm, h.si, h.inverse⟩

/-- Termination, result, write frame and leakage of the complete AAPCS64 routine. -/
theorem bn_mul_mont_correct :
    (∀ s, DispatchPre s → ∃ t u, Run (some .start) s t u ∧ DispatchPost (args s) s u) ∧
      GraphCT DispatchPre Pub ∧ ∃ s, DispatchPre s := by
  refine ⟨?_, ?_, witness4, entry⟩
  · intro s h
    unfold DispatchPre at h
    by_cases k : (args s).k % 4 = 0
    · by_cases sq : (args s).k % 8 = 0 ∧ (args s).x = (args s).y
      · obtain ⟨t,u,e,r,m,out⟩ := sqr.bn_sqr8x_mont_correct.1 s (h.square sq)
        refine ⟨t,u,e,r,m,?_⟩
        simpa only [Args.a, Args.b, sq.2, pow_two] using out
      · obtain ⟨t,u,e,r,m,out⟩ := bn_mul4x_mont_correct.1 s (h.four k sq)
        have := h.small
        have sub := (h.suffix (n := 8*(args s).k+160) (by omega)).2
        exact ⟨t,u,e,r,fun x hx => m x (fun a => hx (sub x a)),out⟩
    · obtain ⟨t,u,e,r,m,out⟩ := bn_mul_mont_generic_correct.1 s (h.generic k)
      have sub := (h.suffix (n := 8*(args s).k+72) (by omega)).2
      exact ⟨t,u,e,r,fun x hx => m x (fun a => hx (sub x a)),out⟩
  · intro s s' t t' u u' h h' pub run run'
    unfold DispatchPre at h h'
    change args s = args s' at pub
    by_cases k : (args s).k % 4 = 0
    · by_cases sq : (args s).k % 8 = 0 ∧ (args s).x = (args s).y
      · exact sqr.constant_time _ _ _ _ _ _ (h.square sq).toTracePre
          (h'.square (pub ▸ sq)).toTracePre pub run run'
      · exact constant_time4 _ _ _ _ _ _ (h.four k sq) (h'.four (pub ▸ k) (pub ▸ sq)) pub run run'
    · exact constant_time _ _ _ _ _ _ (h.generic k) (h'.generic (pub ▸ k)) pub run run'

/-- The same routine on Arm's Sail model: every loaded machine related to an
entry runs to a related exit with the result and write frame above, and
public-equal entries fetch the same PCs and data addresses. -/
theorem bn_mul_mont_sail :
    (∀ s, DispatchPre s → ∃ t u, ArmPilot.Routine.Mont.SailRun (some .start) s t u ∧
      DispatchPost (args s) s u) ∧
      ArmPilot.Routine.Mont.SailCT DispatchPre Pub ∧ ∃ s, DispatchPre s := by
  obtain ⟨correct, ct, witness⟩ := bn_mul_mont_correct
  refine ⟨fun s h => ?_, ArmPilot.Routine.Mont.GraphCT.sail correct ct
    fun _ _ post => post.returned.regs.2.2.2.2.1, witness⟩
  obtain ⟨t, u, run, post⟩ := correct s h
  exact ⟨t, u, ArmPilot.Routine.Mont.Run.sail run post.returned.regs.2.2.2.2.1, post⟩

end rind.aarch64.bn

/-- info: 'rind.aarch64.bn.bn_mul_mont_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.bn.bn_mul_mont_correct

/-- info: rind.witness.noArguments witnesses rind.aarch64.bn.bn_mul_mont_sail; outside facts: [] -/
#guard_msgs in
#check_witness rind.aarch64.bn.bn_mul_mont_sail using rind.witness.noArguments
#bv_axioms rind.aarch64.bn.bn_mul_mont_sail
