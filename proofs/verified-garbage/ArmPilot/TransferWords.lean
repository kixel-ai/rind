module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000

theorem byte_words (t n : Reg) (off : Nat) (h : off < 4096) :
    Decodes (.ldrb t n off) (.ldrb (reg t) (reg n) (.ofNat 12 off) 1 0) ∧
    Decodes (.strb t n off) (.strb (reg t) (reg n) (.ofNat 12 off) 0 0) ∧
    RindDecodes (.ldrbPreDec t n) (.ldrbPre (reg t) (reg n) 511 1 0) ∧
    RindDecodes (.strbPostInc t n) (.strbPost (reg t) (reg n) 1 0 0) := by
  have := reg_lt t
  have := reg_lt n
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [Decodes, RindDecodes, Instr.encode, Instr.encode.ldst, Rind.AArch64.Instr.encode, h, Nat.mod_one,
      Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) h]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem half_words (t n : Reg) (off : Fin 4096) (back : Fin 257) :
    RindDecodes (.strhW t n off) (.strh (reg t) (reg n) (.ofNat 12 off.val) 0 1) ∧
    RindDecodes (.sturhW t n back)
      (.sturh (reg t) (reg n) (.ofNat 9 ((512 - back.val) % 512)) 0 1) := by
  have := reg_lt t
  have := reg_lt n
  have hn : (512 - back.val) % 512 < 2^9 := by omega
  constructor <;> simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) off.isLt, widen hn]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem vector_words (t : VReg) (n : Reg) (off : Nat) (h : off % 16 = 0 ∧ off / 16 < 4096) :
    Decodes (.ldrq t n off) (.ldrV (vec t) (reg n) (.ofNat 12 (off / 16)) 3 0) ∧
    Decodes (.strq t n off) (.strV (vec t) (reg n) (.ofNat 12 (off / 16)) 2 0) ∧
    RindDecodes (.ldrD t n) (.ldrV (vec t) (reg n) 0 1 3) ∧
    ∀ imm : BitVec 8,
      RindDecodes (.ldrQPost t n imm) (.ldrVPost (vec t) (reg n) (imm.setWidth 9) 3 0) ∧
      RindDecodes (.strQPost t n imm) (.strVPost (vec t) (reg n) (imm.setWidth 9) 2 0) := by
  have := vec_lt t
  have := reg_lt n
  refine ⟨?_, ?_, ?_, fun imm => ⟨?_, ?_⟩⟩
  all_goals
    try have hi := imm.isLt
    simp only [Decodes, RindDecodes, Instr.encode, Rind.AArch64.Instr.encode, Instr.encode.ldst,
      ite_eq_left h, Nat.shiftLeft_eq, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen (k := 12) h.2]
      try rw [widen hi]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

private theorem scaled_lane {a b : Nat} (ha : a < 2^5) (hb : b < 2^5) :
    (a ||| b) * 2^16 < 2^32 := by
  have := Nat.or_lt_two_pow ha hb
  omega

theorem lane_words (d : Reg) (n : VReg) :
    (∀ i, i < 16 → RindDecodes (.umovB d n i) (.umov (reg d) (vec n) (BitVec.ofNat 4 i ++ 1#1) 0)) ∧
    (∀ i, i < 4 → Decodes (.umov .w d n i) (.umov (reg d) (vec n) (BitVec.ofNat 2 i ++ 4#3) 0)) ∧
    (∀ i, i < 2 → Decodes (.umov .x d n i) (.umov (reg d) (vec n) (BitVec.ofNat 1 i ++ 8#4) 1)) := by
  have := reg_lt d
  have := vec_lt n
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro i hi
    simp only [Decodes, RindDecodes, Instr.encode, Rind.AArch64.Instr.encode, Enc.imm5,
      Enc.vlog, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    simp only [show 16 / 2^0 = 16 by decide, show 16 / 2^2 = 4 by decide, show 16 / 2^3 = 2 by decide,
      ite_eq_left hi, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve |
          apply Nat.or_lt_two_pow
          · apply Nat.or_lt_two_pow
            · apply Nat.or_lt_two_pow
              · decide
              · apply scaled_lane <;> omega
            · omega
          · omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr]
      first | rw [widen (k := 4) hi] | rw [widen (k := 2) hi] | rw [widen (k := 1) hi]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

theorem ext_words (d n m : VReg) :
    (∀ i, i < 16 → Decodes (.vop (.ext d n m i)) (.ext (vec d) (vec n) (.ofNat 4 i) (vec m) 1)) ∧
    ∀ i : Fin 8, RindDecodes (.ext8 d n m i) (.ext (vec d) (vec n) (.ofNat 4 i.val) (vec m) 0) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  constructor
  · intro i hi
    simp only [Decodes, Instr.encode, VOp.encode, ite_eq_left hi, Enc.v3, Enc.rdnm,
      Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen (k := 4) hi]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide
  · intro i
    have hi : i.val < 2^4 := by omega
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.v3, Enc.rdnm, Nat.shiftLeft_eq,
      Option.some.injEq, List.cons.injEq, and_true]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen hi]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

theorem lane_arithmetic_words (d n m : VReg) :
    Decodes (.vop (.mul d n m)) (.vmul (vec d) (vec n) (vec m) 2 0 1) ∧
    Decodes (.vop (.mla d n m)) (.vmla (vec d) (vec n) (vec m) 2 0 1) ∧
    Decodes (.vop (.mls d n m)) (.vmls (vec d) (vec n) (vec m) 2 1 1) ∧
    Decodes (.vop (.not d n)) (.vnot (vec d) (vec n) 1) ∧
    ∀ arr,
      Decodes (.vop (.add arr d n m)) (.vadd (vec d) (vec n) (vec m) (.ofNat 2 (Enc.vsize arr)) 0 1) ∧
      Decodes (.vop (.sub arr d n m)) (.vsub (vec d) (vec n) (vec m) (.ofNat 2 (Enc.vsize arr)) 1 1) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_, ?_, ?_, fun arr => ⟨?_, ?_⟩⟩
  all_goals
    try have h : Enc.vsize arr < 2^2 := by cases arr <;> decide
    simp only [Decodes, Instr.encode, VOp.encode, Enc.v2, Enc.v3, Enc.rdnm, Option.map_some,
      Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      try rw [widen h]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

end ArmPilot
