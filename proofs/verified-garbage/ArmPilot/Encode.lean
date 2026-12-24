module
public import ArmPilot.Generated.Decode
public import RindIsa.AArch64
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

abbrev reg (r : Reg) := BitVec.ofNat 5 r.index
abbrev vec (r : VReg) := BitVec.ofNat 5 r.index

theorem reg_lt (r : Reg) : r.index < 31 := by cases r <;> decide
theorem vec_lt (r : VReg) : r.index < 32 := by cases r <;> decide
theorem reg_nat (r : Reg) : (reg r).toNat = r.index := Nat.mod_eq_of_lt (by have := reg_lt r; omega)
theorem vec_nat (r : VReg) : (vec r).toNat = r.index := Nat.mod_eq_of_lt (vec_lt r)

/-- Compare the full Nat emitted by VG, before any conversion to bytes. -/
def Decodes (i : Instr) (fields : Fields) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧ dispatch w = some fields

theorem pack {n : Nat} {P : BitVec 32 → Prop} (lt : n < 2^32) (h : P (.ofNat 32 n)) :
    ∃ w : BitVec 32, n = w.toNat ∧ P w :=
  ⟨BitVec.ofNat 32 n, (Nat.mod_eq_of_lt lt).symm, h⟩

theorem widen {x k : Nat} (h : x < 2^k) (le : k ≤ 32 := by decide) :
    BitVec.ofNat 32 x = (BitVec.ofNat k x).setWidth 32 :=
  (BitVec.setWidth_ofNat_of_le_of_lt le h).symm

theorem gpr (r : Reg) : BitVec.ofNat 32 r.index = (reg r).setWidth 32 :=
  widen (k := 5) (by have := reg_lt r; omega)

theorem simd (r : VReg) : BitVec.ofNat 32 r.index = (vec r).setWidth 32 :=
  widen (k := 5) (vec_lt r)

theorem ite_eq_iff {p : Prop} [Decidable p] {a b c : Option Fields} :
    (if p then a else b) = c ↔ (p ∧ a = c) ∨ (¬p ∧ b = c) := by
  by_cases h : p <;> simp [h]

def RindDecodes (i : Rind.AArch64.Instr) (fields : Fields) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧ dispatch w = some fields

theorem imm_words (sz : Size) (d n : Reg) (imm : Nat) (h : imm < 4096) :
    Decodes (.addImm sz d n imm) (.add (reg d) (reg n) (.ofNat 12 imm) 0 0 0 (if sz == .x then 1 else 0)) ∧
    Decodes (.subImm sz d n imm) (.subImm (reg d) (reg n) (.ofNat 12 imm) 0 0 1 (if sz == .x then 1 else 0)) := by
  have := reg_lt d
  have := reg_lt n
  cases sz <;> constructor <;>
    simp only [Decodes, Instr.encode, Enc.addSubImm, Enc.sf, ite_eq_left h, Option.map_some,
      Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) h]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem reg_words (sz : Size) (d n m : Reg) :
    Decodes (.add sz d n m) (.addReg (reg d) (reg n) 0 (reg m) 0 0 0 (if sz == .x then 1 else 0)) ∧
    Decodes (.sub sz d n m) (.sub (reg d) (reg n) 0 (reg m) 0 0 1 (if sz == .x then 1 else 0)) ∧
    Decodes (.adds sz d n m) (.adds (reg d) (reg n) 0 (reg m) 0 1 0 (if sz == .x then 1 else 0)) ∧
    Decodes (.subs sz d n m) (.subs (reg d) (reg n) 0 (reg m) 0 1 1 (if sz == .x then 1 else 0)) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  cases sz <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Decodes, Instr.encode, Enc.sf, Enc.rdnm, Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem mem_words (sz : Size) (t n : Reg) (off : Nat)
    (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    Decodes (.ldr sz t n off) (.ldr (reg t) (reg n) (.ofNat 12 (off / sz.bytes)) 1
      (if sz == .x then 3 else 2)) ∧
    Decodes (.str sz t n off) (.str (reg t) (reg n) (.ofNat 12 (off / sz.bytes)) 0
      (if sz == .x then 3 else 2)) := by
  have := reg_lt t
  have := reg_lt n
  simp only [Decodes, Instr.encode, Instr.encode.ldst, ite_eq_left h, Option.some.injEq,
    List.cons.injEq, and_true]
  have lt := h.2
  cases sz <;> constructor <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | decide | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) lt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem addSp_word (d : Reg) (imm : Nat) (h : imm < 4096) :
    Decodes (.addSp d imm) (.add (reg d) 31 (.ofNat 12 imm) 0 0 0 1) := by
  have := reg_lt d
  simp only [Decodes, Instr.encode, Enc.addSubImm, Enc.sf, Enc.r31, ite_eq_left h, Option.map_some,
    Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) h]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem addLsr_word (d n m : Reg) (sh : Fin 64) :
    RindDecodes (.addLsr d n m sh) (.addReg (reg d) (reg n) (.ofNat 6 sh.val) (reg m) 1 0 0 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Nat.shiftLeft_eq, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 6) sh.isLt]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem sp_words (t : Reg) (off : Nat) (h : off % 8 = 0 ∧ off / 8 < 4096) :
    Decodes (.ldrSp t off) (.ldr (reg t) 31 (.ofNat 12 (off / 8)) 1 3) ∧
    Decodes (.strSp t off) (.str (reg t) 31 (.ofNat 12 (off / 8)) 0 3) := by
  have := reg_lt t
  simp only [Decodes, Instr.encode, Instr.encode.ldst, Enc.r31, ite_eq_left h, Option.some.injEq,
    List.cons.injEq, and_true]
  constructor <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) h.2]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem flags_words (d n : Reg) (imm : Nat) (h : imm < 4096) :
    RindDecodes (.addsImm d n imm) (.addsImm (reg d) (reg n) (.ofNat 12 imm) 0 1 0 1) ∧
    RindDecodes (.subsImm d n imm) (.subsImm (reg d) (reg n) (.ofNat 12 imm) 0 1 1 1) ∧
    RindDecodes (.cmpImm n imm) (.subsImm 31 (reg n) (.ofNat 12 imm) 0 1 1 1) := by
  have := reg_lt d
  have := reg_lt n
  simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.addSubImm, Enc.sf, Enc.r31,
    ite_eq_left h, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) h]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem cmp_word (n m : Reg) :
    RindDecodes (.cmpReg n m) (.subs 31 (reg n) 0 (reg m) 0 1 1 1) ∧
    RindDecodes (.neg n m) (.sub (reg n) 31 0 (reg m) 0 0 1 1) := by
  have := reg_lt n
  have := reg_lt m
  simp only [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Enc.r31, Option.some.injEq,
    List.cons.injEq, and_true]
  constructor <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem aese_word (d n : VReg) :
    Decodes (.vop (.aese d n)) (.aese (vec d) (vec n) 0) := by
  have := vec_lt d
  have := vec_lt n
  simp only [Decodes, Instr.encode, VOp.encode, Enc.v2, Option.map_some, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
    simp [dispatch, ite_eq_iff, vec]
    bv_decide

theorem aesd_word (d n : VReg) :
    Decodes (.vop (.aesd d n)) (.aesd (vec d) (vec n) 1) := by
  have := vec_lt d
  have := vec_lt n
  simp only [Decodes, Instr.encode, VOp.encode, Enc.v2, Option.map_some, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
    simp [dispatch, ite_eq_iff, vec]
    bv_decide

theorem aesimc_word (d n : VReg) :
    Decodes (.vop (.aesimc d n)) (.aesimc (vec d) (vec n) 1) := by
  have := vec_lt d
  have := vec_lt n
  simp only [Decodes, Instr.encode, VOp.encode, Enc.v2, Option.map_some, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
    simp [dispatch, ite_eq_iff, vec]
    bv_decide

theorem xar_word (d m : VReg) (rot : Nat) (h : 1 ≤ rot ∧ rot ≤ 32) :
    Decodes (.vop (.xarS d m rot))
      (.xar 1 (.ofNat 2 ((64 - rot) / 8 % 4)) (.ofNat 3 ((64 - rot) % 8)) (vec m) (vec d)) := by
  have := vec_lt d
  have := vec_lt m
  have hi : (64 - rot) / 32 = 1 := by omega
  have mid : (64 - rot) / 8 % 4 < 2^2 := by omega
  have lo : (64 - rot) % 8 < 2^3 := by omega
  simp only [Decodes, Instr.encode, VOp.encode, ite_eq_left h, Nat.shiftRight_eq_div_pow,
    show 2^5 = 32 by decide, show 2^3 = 8 by decide, hi, Option.map_some, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen mid, widen lo]
    simp [dispatch, ite_eq_iff, vec]
    bv_decide

end ArmPilot
