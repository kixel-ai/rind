module
public import Rind.X86_64.AffineMasks
public import Rind.X86_64.AffineBody
@[expose] public section

/-! Copy all five inputs to the stack before the first helper call. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa FrameX)
open rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem aligned (b : Addr) (ha : b.toNat % 16 = 0) (i : Nat) (he : i % 2 = 0) :
    (b + BitVec.ofNat 64 i * 8#64).toNat % 16 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

def copies (m : Mem) (b : Addr) (x y z u v : Words) :=
  save (save (save (save (save m (wa b 40) x) (wa b 44) y) (wa b 48) z) (wa b 52) u) (wa b 56) v

theorem copy_ok (adx : Bool) (s : S) (b p q : Addr)
    (rF : (⟨b,544⟩ : Region) ∈ s.vg.wr) (rP : (⟨p,96⟩ : Region) ∈ s.vg.wr)
    (rN : (⟨q,64⟩ : Region) ∈ s.vg.rd ++ s.vg.wr)
    (hb : b.toNat + 544 ≤ 2^64) (ha : b.toNat % 16 = 0)
    (hn : q.toNat + 64 ≤ 2^64) (hs : q.toNat + 64 ≤ b.toNat ∨ b.toNat + 544 ≤ q.toNat)
    (hp : s.vg.gpr .rsp = b) (ho : s.vg.gpr .rdi = p) (hi : s.vg.gpr .rsi = p) (hq : s.vg.gpr .rdx = q) :
    let x := load s.vg.mem p
    let y := load s.vg.mem (wa p 4)
    let z := load s.vg.mem (wa p 8)
    let u := load s.vg.mem q
    let v := load s.vg.mem (wa q 4)
    ∃ t, (∃ tr, execBlock I ((start adx).drop 7) s = some (t,tr)) ∧
      t.vg.xmm .xmm0 = (0#64 ++ p) ∧ t.vg.xmm .xmm5 = reduceLanes (fold z) ∧
      t.vg.xmm .xmm4 = 0 ∧ t.vg.xmm .xmm3 = fold v ||| fold u ∧
      t.vg.gpr .rsi = ptr adx (wa p 8) ∧ t.vg.gpr .rdi = wa b 4 ∧
      t.vg.gpr .rbx = q ∧ squareIn adx t z ∧
      t.vg.mem = copies s.vg.mem b x y z u v ∧
      FrameX s t [.rax,.rdx,.rbx,.r14,.r15,.r8,.rsi,.rdi] := by
  cases adx <;>
    simp only [copies, save, fold, reduceLanes, load_lo, load_hi] <;>
    simp only [squareIn, ptr, Bool.false_eq_true,
      ↓reduceIte, load, wa, ea_comb, BitVec.reduceMul, BitVec.sub_eq_add_neg, BitVec.reduceNeg,
      BitVec.add_assoc, BitVec.reduceAdd] <;>
    apply block_of_run
  case h =>
    rw [execBlock_acc]
    wt_run [start, List.drop_succ_cons,List.drop_zero, hp,ho,hi,hq,por_eq,xor_eq,aligned b ha,readW_writeW_disj]
    rfl
  case h =>
    rw [execBlock_acc]
    wt_run [start, List.drop_succ_cons,List.drop_zero, hp,ho,hi,hq,por_eq,xor_eq,aligned b ha,readW_writeW_disj]
    rfl
  all_goals wt_close

theorem load_save_other (m : Mem) (p q : Addr) (x : Words)
    (h : 32 ≤ (p - q).toNat ∧ 32 ≤ (q - p).toNat) : load (save m p x) q = load m q := by
  apply same_load
  intro i hi
  apply save_keeps
  bv_omega

theorem copies_ok (m : Mem) (b : Addr) (x y z u v : Words) :
    let m' := copies m b x y z u v
    Keeps m m' (b - 8) 488 ∧ load m' (wa b 40) = x ∧ load m' (wa b 44) = y ∧
    load m' (wa b 48) = z ∧ load m' (wa b 52) = u ∧ load m' (wa b 56) = v := by
  refine ⟨?_,?_⟩
  · intro a h
    unfold copies
    repeat' rw [save_keeps _ _ _ a (by unfold wa; bv_omega)]
  · simp (disch := (unfold wa; constructor <;> bv_omega)) only [copies, load_save, load_save_other, and_self]

end rind.x86_64.affine
