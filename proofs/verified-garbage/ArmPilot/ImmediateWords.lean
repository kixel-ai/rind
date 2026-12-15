module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1400000

theorem mask_word (d n : Reg) (ones rot : Nat) (h : 0 < ones ∧ ones < 64 ∧ rot < 64) :
    RindDecodes (.andImm d n ones rot)
      (.andI (reg d) (reg n) (.ofNat 6 (ones - 1)) (.ofNat 6 rot) 1 0 1) ∧
    RindDecodes (.eorImm d n ones rot)
      (.eorI (reg d) (reg n) (.ofNat 6 (ones - 1)) (.ofNat 6 rot) 1 2 1) := by
  have := reg_lt d
  have := reg_lt n
  simp [RindDecodes, Rind.AArch64.Instr.encode, h, Nat.shiftLeft_eq]
  have lt : ones - 1 < 2^6 := by omega
  constructor <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 6) h.2.2, widen lt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem bitfield_words (sz : Size) (d n : Reg) (sh : Nat) (h : sh < sz.bits) :
    let b : BitVec 1 := if sz == .x then 1 else 0
    Decodes (.lsr sz d n sh)
      (.ubfm (reg d) (reg n) (.ofNat 6 (sz.bits - 1)) (.ofNat 6 sh) b 2 b) ∧
    Decodes (.lsl sz d n sh)
      (.ubfm (reg d) (reg n) (.ofNat 6 (sz.bits - 1 - sh)) (.ofNat 6 ((sz.bits - sh) % sz.bits)) b 2 b) := by
  have := reg_lt d
  have := reg_lt n
  have w : sz.bits ≤ 64 := by cases sz <;> decide
  have l : sz.bits - 1 - sh < 2^6 := by omega
  have r : (sz.bits - sh) % sz.bits < 2^6 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) w
  have u : sh < 2^6 := by omega
  cases sz <;> constructor <;> simp only [Decodes, Instr.encode, ite_eq_left h, Enc.nBit, Enc.sf,
    Option.some.injEq, List.cons.injEq, and_true] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen l, widen r, widen u]
      simp [dispatch, ite_eq_iff, reg, Size.bits]
      bv_decide

def tableFields (x : Bool) (len : Nat) (d n m : VReg) : Fields :=
  if x then .tbx (vec d) (vec n) 1 (.ofNat 2 (len-1)) (vec m) 1
  else .tbl (vec d) (vec n) 0 (.ofNat 2 (len-1)) (vec m) 1

theorem table_words (d n m : VReg) :
    Decodes (.vop (.tbl d n m)) (tableFields false 1 d n m) ∧
    ∀ x len, 1 ≤ len ∧ len ≤ 4 → Decodes (.vop (.tblN x len d n m)) (tableFields x len d n m) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, fun x len h => ?_⟩
  · simp [Decodes, Instr.encode, VOp.encode, Enc.v3, Enc.rdnm]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec, tableFields]
      bv_decide
  have hl : len - 1 < 2^2 := by omega
  cases x <;> simp [Decodes, Instr.encode, VOp.encode, h, Enc.v3, Enc.rdnm] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen hl]
      simp [dispatch, ite_eq_iff, vec, tableFields]
      bv_decide

def moviFields (d : VReg) (i : BitVec 8) (op q : BitVec 1) :=
  Fields.movi (vec d) (i.extractLsb' 0 1) (i.extractLsb' 1 1) (i.extractLsb' 2 1)
    (i.extractLsb' 3 1) (i.extractLsb' 4 1) 14 (i.extractLsb' 5 1) (i.extractLsb' 6 1) (i.extractLsb' 7 1) op q

theorem movi_words (d : VReg) :
    Decodes (.vop (.movi0 d)) (moviFields d 0 1 1) ∧
    RindDecodes (.moviZero8 d) (moviFields d 0 0 0) ∧
    ∀ i, RindDecodes (.moviB d i) (moviFields d i 0 1) := by
  have := vec_lt d
  refine ⟨?_, ?_, fun i => ?_⟩
  all_goals
    simp [Decodes, RindDecodes, Instr.encode, VOp.encode, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      try
        have hi : BitVec.ofNat 32 (i.toNat / 32) = (i.extractLsb' 5 3).setWidth 32 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          omega
        have lo : BitVec.ofNat 32 (i.toNat % 32) = (i.extractLsb' 0 5).setWidth 32 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ofNat]
        rw [hi, lo]
      simp [dispatch, ite_eq_iff, vec, moviFields]
      bv_decide

end ArmPilot
