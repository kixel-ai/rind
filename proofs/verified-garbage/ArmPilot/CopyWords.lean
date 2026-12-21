module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1600000

def laneCode (a : VArr) (i : Nat) := (i <<< (Enc.vlog a + 1)) ||| (1 <<< Enc.vlog a)
def sourceCode (a : VArr) (j : Nat) := j <<< Enc.vlog a

private theorem lane_lt (a : VArr) (i : Nat) (h : i < 128 / a.esize) :
    i < 16 >>> Enc.vlog a ∧ laneCode a i < 2^5 ∧ sourceCode a i < 2^4 := by
  cases a <;> simp [VArr.esize, Enc.vlog, laneCode, sourceCode, Nat.shiftLeft_eq] at h ⊢
  all_goals refine ⟨by omega, ?_, by omega⟩
  all_goals apply Nat.or_lt_two_pow (n := 5) <;> omega

theorem copy_words (a : VArr) (d n : VReg) (r : Reg) (i : Nat) (hi : i < 128 / a.esize) :
    Decodes (.vop (.ins a d i r)) (.ins (vec d) (reg r) (.ofNat 5 (laneCode a i))) ∧
    Decodes (.vop (.dupE a d n i)) (.dupE (vec d) (vec n) (.ofNat 5 (laneCode a i)) 1) ∧
    ∀ j, j < 128 / a.esize → Decodes (.vop (.insE a d i n j))
      (.insE (vec d) (vec n) (.ofNat 4 (sourceCode a j)) (.ofNat 5 (laneCode a i))) := by
  have := vec_lt d
  have := vec_lt n
  have := reg_lt r
  obtain ⟨h, l, _⟩ := lane_lt a i hi
  have code : Enc.imm5 a i = some (laneCode a i) := by simp [Enc.imm5, h, laneCode]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  case refine_3 =>
    obtain ⟨k, _, u⟩ := lane_lt a j hj
    unfold sourceCode at u ⊢
    simp [Decodes, Instr.encode, VOp.encode, code, k]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen l, widen u]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide
  all_goals
    simp [Decodes, Instr.encode, VOp.encode, code]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen l]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

theorem dup_words (a : VArr) (d n : VReg) (r : Reg) :
    Decodes (.vop (.dup a d r)) (.dup (vec d) (reg r) (.ofNat 5 (laneCode a 0)) 1) ∧
    ∀ i, i < 4 → Decodes (.vop (.dupS d n i)) (.dupS (vec d) (vec n) (.ofNat 5 (laneCode .s4 i))) := by
  have := vec_lt d
  have := vec_lt n
  have := reg_lt r
  have code (b : VArr) (i) (h : i < 128 / b.esize) : Enc.imm5 b i = some (laneCode b i) := by
    simp [Enc.imm5, (lane_lt b i h).1, laneCode]
  constructor
  · have h : 0 < 128 / a.esize := by cases a <;> decide
    have l := (lane_lt a 0 h).2.1
    simp [Decodes, Instr.encode, VOp.encode, code _ _ h]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen l]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide
  · intro i h
    have l := (lane_lt .s4 i h).2.1
    simp [Decodes, Instr.encode, VOp.encode, code .s4 i h]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen l]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

def indexedFields (op : VMulHOp) (d n m : VReg) (i : Nat) : Fields :=
  let h := BitVec.ofNat 1 (i / 4)
  let l := BitVec.ofNat 1 (i / 2 % 2)
  let low := BitVec.ofNat 1 (i % 2)
  let rm := BitVec.ofNat 4 m.index
  match op with
  | .mul => .mulE (vec d) (vec n) h rm low l 1 1
  | .mla => .mlaE (vec d) (vec n) h 0 rm low l 1 1
  | .mls => .mlsE (vec d) (vec n) h 1 rm low l 1 1
  | .sqdmulh => .sqdmE (vec d) (vec n) h 0 rm low l 1 1
  | .sqrdmulh => .sqrdmE (vec d) (vec n) h 1 rm low l 1 1

theorem indexed_word (op : VMulHOp) (d n m : VReg) (i : Nat) (h : m.index < 16 ∧ i < 8) :
    Decodes (.vop (.mulHE op d n m i)) (indexedFields op d n m i) := by
  have := vec_lt d
  have := vec_lt n
  have top : i / 4 < 2^1 := by omega
  have mid : i / 2 % 2 < 2^1 := by omega
  have low : i % 2 < 2^1 := by omega
  cases op <;> simp [Decodes, Instr.encode, VOp.encode, h, Nat.shiftRight_eq_div_pow] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen (k := 4) h.1, simd, widen top, widen mid, widen low]
      simp [dispatch, ite_eq_iff, vec, indexedFields]
      bv_decide

end ArmPilot
