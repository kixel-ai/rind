module
public import Rind.X86_64.AffineCopy
@[expose] public section

/-! The three SIMD selections write Z first, then X and Y. Each selection
reads only stack copies or the table, even with the output aliased to P. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa FrameX)
open rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def saveMix (m : Mem) (p : Addr) (l r : X) (a b d : Words) : Mem :=
  (m.writeW p (blend l r a.lo b.lo d.lo)).writeW (wa p 2) (blend l r a.hi b.hi d.hi)

theorem saveMix_eq (m : Mem) (p : Addr) (l r : Prop) [Decidable l] [Decidable r] (a b d : Words) :
    saveMix m p (mask l) (mask r) a b d = save m p (if r then a else if l then b else d) := by
  simp only [saveMix, blend_mask, save]
  split_ifs <;> rfl

theorem syms_setXmm (s : VG.X86_64.State) (d : XReg) (v : X) : (s.setXmm d v).syms = s.syms := rfl
theorem restore_ptr (p : Addr) : (((0 : BitVec 64) ++ p).extractLsb' 0 64) = p := by bv_decide

theorem z_ok (s : S) (b p k : Addr)
    (rF : (⟨b,544⟩ : Region) ∈ s.vg.wr) (rP : (⟨p,96⟩ : Region) ∈ s.vg.wr)
    (rN : (⟨k,200⟩ : Region) ∈ s.vg.rd ++ s.vg.wr)
    (ha : b.toNat % 16 = 0) (hk : k.toNat % 16 = 0)
    (hp : s.vg.gpr .rsp = b) (ho : s.vg.xmm .xmm0 = 0#64 ++ p) (hs : s.vg.syms polyName = k) :
    ∃ t, (∃ tr, execBlock I (finish.take 23) s = some (t,tr)) ∧
      t.vg.xmm .xmm5 = s.vg.xmm .xmm5 ∧ t.vg.xmm .xmm4 = s.vg.xmm .xmm4 ∧ t.vg.gpr .rdi = p ∧
      t.vg.mem = saveMix s.vg.mem (wa p 8) (s.vg.xmm .xmm5) (s.vg.xmm .xmm4)
        (load s.vg.mem (wa b 48)) (load s.vg.mem (wa k 16)) (load s.vg.mem (wa b 36)) ∧
      FrameX s t [.rdi] := by
  simp only [saveMix, blend, load_lo, load_hi, wa, ea_comb, BitVec.reduceAdd]
  apply block_of_run
  · rw [execBlock_acc]
    wt_run [finish,List.take_succ_cons,List.take_zero,hp,ho,hs,restore_ptr,aligned b ha,aligned k hk,
      Rind.X86_64.Mem.ea,syms_setReg,syms_setXmm,XBinOp.eval]
    rfl
  · wt_close

inductive XY : Nat → Nat → Nat → Nat → Nat → Prop
  | x : XY 23 40 52 28 0
  | y : XY 45 44 56 32 4

theorem xy_ok (s : S) (b p : Addr) {j a u d o : Nat} (site : XY j a u d o)
    (rF : (⟨b,544⟩ : Region) ∈ s.vg.wr) (rP : (⟨p,96⟩ : Region) ∈ s.vg.wr)
    (ha : b.toNat % 16 = 0) (hp : s.vg.gpr .rsp = b) (ho : s.vg.gpr .rdi = p) :
    ∃ t, (∃ tr, execBlock I ((finish.drop j).take 22) s = some (t,tr)) ∧
      t.vg.xmm .xmm5 = s.vg.xmm .xmm5 ∧ t.vg.xmm .xmm4 = s.vg.xmm .xmm4 ∧
      t.vg.mem = saveMix s.vg.mem (wa p o) (s.vg.xmm .xmm5) (s.vg.xmm .xmm4)
        (load s.vg.mem (wa b a)) (load s.vg.mem (wa b u)) (load s.vg.mem (wa b d)) ∧
      FrameX s t [] := by
  -- Keep the known pointer explicit, as after MOVQ in the Z block. This
  -- prevents defeq from reducing a long chain of SIMD register updates.
  have seeded : { s with vg := s.vg.setReg .rdi p } = s := by
    have e : (fun r : Reg => if r = .rdi then p else s.vg.gpr r) = s.vg.gpr := by
      funext r; split
      · subst r; exact ho.symm
      · rfl
    simp only [VG.X86_64.State.setReg, e]
  cases site <;>
    simp only [finish,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,mul4x.wa_zero] <;>
    simp only [saveMix, blend, load_lo, load_hi, wa, ea_comb, BitVec.reduceAdd] <;>
    apply block_of_run
  case h =>
    rw [← seeded,execBlock_acc]
    wt_run [hp,aligned b ha,
      Rind.X86_64.Mem.ea,XBinOp.eval]
    rfl
  case h =>
    rw [← seeded,execBlock_acc]
    wt_run [hp,aligned b ha,
      Rind.X86_64.Mem.ea,XBinOp.eval]
    rfl
  all_goals wt_close
  all_goals split <;> first | rfl | (subst_vars; rfl)

end rind.x86_64.affine
