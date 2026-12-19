module
public import ArmPilot.ImmediateWords
public import ArmPilot.Rind
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

private def field (x : BitVec w) (s r : Nat) :=
  let wm := ROR (BitVec.ofNat w (2^(s+1)-1)) r
  let tm := BitVec.ofNat w (2^((s+w-r)%w+1)-1)
  ((ROR x r) &&& wm) &&& tm

private theorem right (x : BitVec w) (k : Nat) (h : k < w) :
    field x (w-1) k = x >>> k := by
  have diff : (w-1+w-k)%w+1 = w-k := by
    rw [show w-1+w-k = w + (w-1-k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [field, diff, rotate, BitVec.getLsbD_and, BitVec.getLsbD_rotateRight_of_lt h,
    BitVec.getLsbD_ushiftRight]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases lt : i < w-k
  · simp [show k + i < w by omega, show w - 1 + 1 = w by omega, hi, lt]
  · simp [lt, BitVec.getLsbD_of_ge x _ (show w ≤ k + i by omega)]

private theorem left (x : BitVec w) (k : Nat) (h : k < w) :
    field x (w-1-k) ((w-k)%w) = x <<< k := by
  by_cases z : k = 0
  · subst k
    simp [right x 0 h]
  have r : w-k < w := by omega
  have diff : (w-1-k+w-(w-k))%w+1 = w := by
    rw [show w-1-k+w-(w-k) = w-1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [field, Nat.mod_eq_of_lt r, diff, rotate, BitVec.getLsbD_and, BitVec.getLsbD_rotateRight_of_lt r,
    BitVec.getLsbD_shiftLeft, show w-(w-k) = k by omega, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases lt : i < k
  · simp [lt, show ¬ w-k+i < w-1-k+1 by omega]
  · simp [lt, hi, show i-k < w by omega, show i-k < w-1-k+1 by omega]

private theorem bitfield (sz : Size) (d n : Reg) (s r : Nat) (hs : s < sz.bits) (hr : r < sz.bits)
    (a : Machine) :
    let b : BitVec 1 := if sz == .x then 1 else 0
    execute (.ubfm (reg d) (reg n) (.ofNat 6 s) (.ofNat 6 r) b 2 b) a =
      some (a.writeX d.index ((field ((a.x n.index).setWidth sz.bits) s r).setWidth 64)) := by
  have bound : sz.bits ≤ 64 := by cases sz <;> decide
  have fit (k) (h : k < sz.bits) : (BitVec.ofNat 6 k).toNat = k := Nat.mod_eq_of_lt (by omega)
  have low (k) (h : k < 32) : (BitVec.ofNat 6 k).extractLsb' 5 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have fs := fit s hs
  have fr := fit r hr
  cases sz <;> simp only [Size.bits] at hs hr ⊢
  · simp only [execute, run, decode_ubfm_aarch64_instrs_integer_bitfield, DecodeBitMasks, reg_nat,
      low s hs, low r hr, fs, fr, execute_aarch64_instrs_integer_bitfield, X_read, X_set, normal,
      show (if Size.w == Size.x then 1 else 0 : BitVec 1) = 0#1 by decide, beq_self_eq_true,
      ↓reduceIte, show (0#1 == 1#1) = false by decide, Bool.false_eq_true, hs, decide_true]
    change some (a.writeX d.index ((0#32 &&& _ ||| ((0#32 &&& _ ||| _) &&& _)).setWidth 64)) = _
    simp [field, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr] <;> rfl
  · simp only [execute, run, decode_ubfm_aarch64_instrs_integer_bitfield, DecodeBitMasks, reg_nat,
      fs, fr, execute_aarch64_instrs_integer_bitfield, X_read, X_set, normal]
    change some (a.writeX d.index ((0#64 &&& _ ||| ((0#64 &&& _ ||| _) &&& _)).setWidth 64)) = _
    simp [field, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hr] <;> rfl

theorem scalar_shifts (sz : Size) (d n : Reg) (sh : Nat) (h : sh < sz.bits) :
    Refines execute (.lsr sz d n sh) ∧ Refines execute (.lsl sz d n sh) := by
  obtain ⟨rwrd, lwrd⟩ := bitfield_words sz d n sh h
  constructor
  · apply rwrd.refines rfl
    intro s a t rel _ ok
    simp only [exec, ite_eq_left h, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, rel.write sz d _⟩
    rw [bitfield sz d n _ _ (by omega) h, right _ _ h, rel.gpr]
    rfl
  · apply lwrd.refines rfl
    intro s a t rel _ ok
    simp only [exec, ite_eq_left h, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, rel.write sz d _⟩
    rw [bitfield sz d n _ _ (by omega) (Nat.mod_lt _ (by omega)), left _ _ h, rel.gpr]
    rfl

theorem mask_refines (d n : Reg) (ones rot : Nat) (hl : 0 < ones ∧ ones < 64 ∧ rot < 64) :
    RindRefines execute (.andImm d n ones rot) ∧ RindRefines execute (.eorImm d n ones rot) := by
  obtain ⟨wa, we⟩ := mask_word d n ones rot hl
  have hs : (BitVec.ofNat 6 (ones-1)).toNat = ones-1 := Nat.mod_eq_of_lt (by omega)
  have hr : (BitVec.ofNat 6 rot).toNat = rot := Nat.mod_eq_of_lt hl.2.2
  have ne : (ones - 1 == 63) = false := by simp; omega
  refine ⟨wa.refines rfl ?_, we.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, ite_eq_left hl, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    simp only [execute, run, decode_and_log_imm_aarch64_instrs_integer_logical_immediate, reg_nat, DecodeBitMasks,
      execute_aarch64_instrs_integer_logical_immediate, hs, hr, X_read, X_set, normal, ← h.gpr, show ((1 : BitVec 1) == 1#1) = true by decide, ↓reduceIte,
      Nat.mod_eq_of_lt (show ones-1 < 64 by omega), show 64 - 1 = 63 by decide, ne]
  · change some (a.writeX d.index (((a.x n.index).setWidth 64 &&&
      ROR (BitVec.ofNat 64 (2^(ones-1+1)-1)) (rot%64)).setWidth 64)) = _
    rw [Nat.mod_eq_of_lt hl.2.2, Nat.sub_add_cancel hl.1, rotate]
    rfl
  · change some (a.writeX d.index (((a.x n.index).setWidth 64 ^^^
      ROR (BitVec.ofNat 64 (2^(ones-1+1)-1)) (rot%64)).setWidth 64)) = _
    rw [Nat.mod_eq_of_lt hl.2.2, Nat.sub_add_cancel hl.1, rotate]
    rfl

private theorem wordFields (d n : Reg) (k : Fin 32) (l : Fin 31) :
    RindDecodes (.ubfxW d n k) (.ubfm (reg d) (reg n) (.ofNat 6 k.val) (.ofNat 6 k.val) 0 2 0) ∧
    RindDecodes (.andImmW d n l) (.andI (reg d) (reg n) (.ofNat 6 l.val) 0 0 0 0) := by
  have := reg_lt d
  have := reg_lt n
  have hk : k.val < 2^6 := by omega
  have hl : l.val < 2^6 := by omega
  constructor <;> simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq] <;> apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hk, widen hl]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem ubfxW_refines (d n : Reg) (k : Fin 32) : RindRefines execute (.ubfxW d n k) := by
  apply (wordFields d n k 0).1.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst u
  refine ⟨_, ?_, liftResult h (h.write .w d _)⟩
  have one (x : BitVec 32) : field x k.val k.val = (x.extractLsb' k.val 1).setWidth 32 := by
    ext i hi
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
    simp only [field, show (k.val + 32 - k.val) % 32 = 0 by omega, rotate,
      BitVec.getLsbD_and, BitVec.getLsbD_rotateRight_of_lt k.isLt, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases e : i = 0
    · simp [e, k.isLt, show 32 - k.val ≠ 0 by omega]
    · simp [show ¬ i < 1 by omega, hi]
  have bf := bitfield .w d n _ _ k.isLt k.isLt a
  simp only [show (Size.w == Size.x) = false by decide, Bool.false_eq_true, ↓reduceIte, Size.bits, one, h.gpr] at bf
  exact bf

theorem andImmW_refines (d n : Reg) (l : Fin 31) : RindRefines execute (.andImmW d n l) := by
  apply (wordFields d n 0 l).2.refines rfl
  intro s a u h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst u
  refine ⟨_, ?_, liftResult h (h.write .w d _)⟩
  have hs : (BitVec.ofNat 6 l.val).toNat = l.val := Nat.mod_eq_of_lt (by omega)
  have small : l.val < 32 := by omega
  have ne : (l.val == 31) = false := by simp; omega
  simp only [execute, run, decode_and_log_imm_aarch64_instrs_integer_logical_immediate, reg_nat,
    DecodeBitMasks, execute_aarch64_instrs_integer_logical_immediate, hs, X_read, X_set, normal,
    show ((0 : BitVec 1) == 1#1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    small, decide_true, Nat.mod_eq_of_lt small, show 32 - 1 = 31 by decide, ne]
  change some (a.writeX d.index (((a.x n.index).setWidth 32 &&&
    ROR (BitVec.ofNat 32 (2^(l.val+1)-1)) 0).setWidth 64)) = _
  rw [rotate, h.gpr]
  simp [BitVec.rotateRight, BitVec.rotateRightAux, State.read, Size.bits]

end ArmPilot
