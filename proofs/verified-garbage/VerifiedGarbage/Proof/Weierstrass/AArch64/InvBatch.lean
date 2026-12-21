module

public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvBatchStart
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvRed
public import VerifiedGarbage.Proof.Divstep.TcS
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvPacked
public import VerifiedGarbage.Proof.Weierstrass.AArch64.InvSpec
import VerifiedGarbage.Proof.Divstep.Tc
import VerifiedGarbage.Proof.Divstep.Batch
import VerifiedGarbage.Proof.Weierstrass.AArch64.InvWords
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.CallInline
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Weierstrass.AArch64.Loop
import Mathlib.Tactic.LinearCombination
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Lit
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inversion by divsteps on AArch64: a batch

The signed linear combinations of a batch as integers modulo the words'
range (`linM_ok`), the shift by 59 of a multiple of `2^59` (`shrM_ok`), and a
batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` updated by
their matrix, as `Divstep.batch` (`batch_ok`). For `InvCfg.inv`, the same with
`a`, `b` signed in `n + 1` words: one word of Montgomery reduction left signed
(`mredS_ok`, `Divstep.mredRaw`), a signed number in `(-p, 2p)` brought into
`[0, p)` at the end (`normC_ok`, `Divstep.norm`), and a batch as
`Divstep.batchS` (`batchS_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.AArch64

open VG VG.AArch64 VG.Impl.Mont.AArch64 VG.Impl.Mont VG.Impl.Weierstrass.AArch64
open VG.Proof.Mont.AArch64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)

/-- `[T] = u [x] + v [y]` modulo `2^(64 K)`, for words `u`, `v` (signed) in `w`, `w'`. -/
theorem linM_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {T x y k K : Nat} (h1 : 1 ≤ k) (hkK : k ≤ K) (hK : 2 ≤ K) (hk' : K ≤ k + 1)
    (hx : x + 8 * k ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * k ≤ size) (hy8 : y % 8 = 0)
    (hT : T + 8 * K ≤ size) (hT8 : T % 8 = 0)
    (hTx : T + 8 * K ≤ x ∨ x + 8 * k ≤ T) (hTy : T + 8 * K ≤ y ∨ y + 8 * k ≤ T) :
    WP isa (.block (maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y k K)) s fun t =>
      (wordsVal t.mem base T K : Int) % ((2 ^ (64 * K) : Nat) : Int) =
        ((s.gpr w).toInt * wordsVal s.mem base x k + (s.gpr w').toInt * wordsVal s.mem base y k) %
          ((2 ^ (64 * K) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧ Outside base T (8 * K) s.mem t.mem := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw hw'
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (maskOf_ok s (d := .x16) (r := w) h12 (by decide)) fun s₁ ⟨g₁, m₁, k₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (maskOf_ok s₁ (d := .x17) (r := w') (by rw [k₁.gpr _ (by decide), h12]) (by decide))
    fun s₂ ⟨g₂, m₂, k₂, _⟩ => ?_
  obtain hs₂ := (hs.of_keeps k₁ (by decide)).of_keeps k₂ (by decide)
  obtain ew : s₂.gpr w = s.gpr w := by
    rw [k₂.gpr _ (by simp [hw.2.2.2.2.2.2.2.2]), k₁.gpr _ (by simp [hw.2.2.2.2.2.2.2.1])]
  obtain ew' : s₂.gpr w' = s.gpr w' := by
    rw [k₂.gpr _ (by simp [hw'.2.2.2.2.2.2.2.2]), k₁.gpr _ (by simp [hw'.2.2.2.2.2.2.2.1])]
  obtain g₁' : (s₂.gpr .x16).toNat = sgnW (s.gpr w) := by rw [k₂.gpr _ (by decide), g₁]
  obtain g₂' : (s₂.gpr .x17).toNat = sgnW (s.gpr w') := by rw [g₂, k₁.gpr _ (by simp [hw'.2.2.2.2.2.2.2.1])]
  obtain m₂' : s₂.mem = s.mem := by rw [k₂.mem, k₁.mem]
  refine WP.mono (lin_ok hs₂ (w := w) (w' := w') (mw := .x16) (mw' := .x17)
    (by simp [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1])
    (by simp [hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2.1, hw'.2.2.2.2.2.1])
    (by decide) (by decide) (by rw [k₂.gpr _ (by decide)]; exact m₁) m₂
    (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), h12]) h1 hkK hK hk' hx hx8 hy hy8 hT hT8 hTx hTy)
    fun t ⟨e, kt, O⟩ => ⟨?_, ((Keeps.regs k₁).mono (by decide)).trans (((Keeps.regs k₂).mono (by decide)).trans
      (kt.mono (by decide))), by rw [← m₂']; exact O⟩
  rw [masked_sgn g₁', masked_sgn g₂', ew, ew', m₂'] at e
  obtain e' := congrArg (Nat.cast : Nat → Int) e
  push_cast at e'
  rw [← Divstep.toInt_sgn, ← Divstep.toInt_sgn]
  refine Divstep.lin_words (X' := wordsVal s.mem base x (K - 1)) (Y' := wordsVal s.mem base y (K - 1)) ?_ ?_ ?_
  · have := shifted_cong s.mem base x (k := k) (K := K) (by omega_using [hk']) (by omega_using [hK]); push_cast at this; exact this
  · have := shifted_cong s.mem base y (k := k) (K := K) (by omega_using [hk']) (by omega_using [hK]); push_cast at this; exact this
  · push_cast; convert e' using 3

/-! ## The linear combinations, called -/

/-- The registers `linFn` changes. -/
abbrev linRegs : List Reg := [.x2, .x3, .x8, .x9, .x10, .x11, .x13, .x14, .x15, .x16, .x17]

/-- The signed product of a word and a signed word, from the unsigned one. -/
theorem toInt_mul_toNat (w a : BitVec 64) :
    w.toInt * (a.toNat : Int) = (w.toNat * a.toNat : Nat) - 2 ^ 64 * (if 2 ^ 63 ≤ w.toNat then (a.toNat : Int) else 0) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := w.isLt
  by_cases h : 2 ^ 63 ≤ w.toNat
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega_using [h])), ite_eq_left_of_eq_true _ _ (eq_true h),
      Int.sub_mul, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega_using [h])), ite_eq_right_of_eq_false _ _ (eq_false h),
      Int.natCast_mul, Int.mul_zero, Int.sub_zero]

/-- `x16 + 2^64 x17 ≡ w a` modulo `2^128`, signed in `w = x4`, for `a = x14`. -/
theorem linMul_ok (s : State) (h10 : (s.gpr .x10).toNat = sgnW (s.gpr .x4)) (hm : IsMask (s.gpr .x10)) :
    WP isa (.block [.mul .x .x16 .x4 .x14, .umulh .x17 .x4 .x14, .logic .and .x .x14 .x14 .x10,
      .sub .x .x17 .x17 .x14]) s fun t =>
      (((t.gpr .x16).toNat : Int) + 2 ^ 64 * (t.gpr .x17).toNat -
        (s.gpr .x4).toInt * (s.gpr .x14).toNat) % 2 ^ 128 = 0 ∧ Keeps [.x14, .x16, .x17] s t := by
  obtain hP := umulh_le (s.gpr .x4) (s.gpr .x14)
  obtain hand : (s.gpr .x14 &&& s.gpr .x10).toNat = if 2 ^ 63 ≤ (s.gpr .x4).toNat then (s.gpr .x14).toNat else 0 := by
    rw [and_mask hm, masked_sgn h10]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [toInt_mul_toNat]
    obtain h1 : (s.gpr .x4 * s.gpr .x14).toNat = ((s.gpr .x4).toNat * (s.gpr .x14).toNat) % 2 ^ 64 := mul_toNat _ _
    rw [h1, BitVec.toNat_sub, hand, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP (by decide))]
    have := (s.gpr .x14).isLt
    have hd := Nat.mod_add_div ((s.gpr .x4).toNat * (s.gpr .x14).toNat) (2 ^ 64)
    generalize (s.gpr .x4).toNat * (s.gpr .x14).toNat = P at *
    generalize (s.gpr .x14).toNat = a at *
    by_cases hs : 2 ^ 63 ≤ (s.gpr .x4).toNat
    · simp only [hs, ↓reduceIte]
      omega_arith
    · simp only [hs, ↓reduceIte]
      omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2, ↓reduceIte]

/-- `x16 + 2^64 x17` plus `w' b` modulo `2^128`, signed in `w' = x5`, for `b = x15`. -/
theorem linMla_ok (s : State) (h11 : (s.gpr .x11).toNat = sgnW (s.gpr .x5)) (hm : IsMask (s.gpr .x11)) :
    WP isa (.block [.mul .x .x14 .x5 .x15, .adds .x .x16 .x16 .x14, .umulh .x14 .x5 .x15,
      .logic .and .x .x15 .x15 .x11, .sub .x .x14 .x14 .x15, .adc .x .x17 .x17 .x14]) s fun t =>
      (((t.gpr .x16).toNat : Int) + 2 ^ 64 * (t.gpr .x17).toNat -
        ((s.gpr .x16).toNat + 2 ^ 64 * (s.gpr .x17).toNat + (s.gpr .x5).toInt * (s.gpr .x15).toNat)) % 2 ^ 128 = 0 ∧
      Keeps [.x14, .x15, .x16, .x17] s t := by
  obtain hP := umulh_le (s.gpr .x5) (s.gpr .x15)
  obtain hand : (s.gpr .x15 &&& s.gpr .x11).toNat = if 2 ^ 63 ≤ (s.gpr .x5).toNat then (s.gpr .x15).toNat else 0 := by
    rw [and_mask hm, masked_sgn h11]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, RegUpd.c_write, reduceCtorEq, ↓reduceIte, Option.some.injEq,
    exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [toInt_mul_toNat]
    obtain h1 : (s.gpr .x5 * s.gpr .x15).toNat = ((s.gpr .x5).toNat * (s.gpr .x15).toNat) % 2 ^ 64 := mul_toNat _ _
    simp only [BitVec.toNat_add, BitVec.toNat_sub, hand, BitVec.toNat_ofNat, h1, Bool.toNat,
      Bool.cond_decide, Bool.cond_false, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hP (by decide : 2 ^ 64 - 2 < 2 ^ 64))]
    have := (s.gpr .x15).isLt; have := (s.gpr .x16).isLt; have := (s.gpr .x17).isLt
    have hd := Nat.mod_add_div ((s.gpr .x5).toNat * (s.gpr .x15).toNat) (2 ^ 64)
    dsimp only [Size.bits]
    generalize (s.gpr .x5).toNat * (s.gpr .x15).toNat = P at *
    generalize (s.gpr .x15).toNat = a at *
    generalize (s.gpr .x16).toNat = l at *
    generalize (s.gpr .x17).toNat = h at *
    by_cases hs : 2 ^ 63 ≤ (s.gpr .x5).toNat
    all_goals
      simp only [hs, ↓reduceIte]
      split <;> omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]

/-- `x16 + 2^64 x17` plus the signed carry `x13` modulo `2^128`, into `x16 + 2^64 x13`. -/
theorem linCarry_ok (s : State) (h12 : s.gpr .x12 = 0) :
    WP isa (.block [.lsr .x .x14 .x13 63, .sub .x .x17 .x17 .x14, .adds .x .x16 .x16 .x13,
      .adc .x .x13 .x17 .x12]) s fun t =>
      (((t.gpr .x16).toNat : Int) + 2 ^ 64 * (t.gpr .x13).toNat -
        ((s.gpr .x16).toNat + 2 ^ 64 * (s.gpr .x17).toNat + (s.gpr .x13).toInt)) % 2 ^ 128 = 0 ∧
      Keeps [.x13, .x14, .x16, .x17] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    RegUpd.gpr_addWithCarry, RegUpd.c_addWithCarry, reduceCtorEq, ↓reduceIte, Option.some.injEq,
    exists_eq_left', show 63 < Size.x.bits from by decide, h12]
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Bool.toNat,
      BitVec.ofNat_eq_ofNat, Bool.cond_decide, Bool.cond_false, Nat.zero_mod, Nat.add_zero, Nat.mod_mod,
      Nat.shiftRight_eq_div_pow]
    have := (s.gpr .x16).isLt; have := (s.gpr .x17).isLt; have := (s.gpr .x13).isLt
    dsimp only [Size.bits]
    generalize (s.gpr .x13).toNat = c at *
    generalize (s.gpr .x16).toNat = l at *
    generalize (s.gpr .x17).toNat = h at *
    split <;> split <;> omega_arith
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, RegUpd.gpr_addWithCarry, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]

/-- A number modulo `2^128` of less than 127 bits, signed. -/
theorem lin_exact {l h V : Int} {hw : BitVec 64} (hl0 : 0 ≤ l) (hl : l < 2 ^ 64) (hh : h = hw.toNat)
    (e : (l + 2 ^ 64 * h - V) % 2 ^ 128 = 0) (h1 : -2 ^ 126 ≤ V) (h2 : V ≤ 2 ^ 126) :
    l + 2 ^ 64 * hw.toInt = V := by
  subst hh
  have := hw.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega_arith

/-- A row's signed product by a word. -/
theorem mul_bound {w : Int} {a : Nat} (ha : a < 2 ^ 64) : -(2 ^ 64 * |w|) ≤ w * a ∧ w * a ≤ 2 ^ 64 * |w| := by
  have h : |w * (a : Int)| ≤ 2 ^ 64 * |w| := by
    rw [abs_mul, Int.mul_comm, abs_of_nonneg (Int.natCast_nonneg a)]
    exact Int.mul_le_mul_of_nonneg_right (by omega_arith) (abs_nonneg w)
  exact ⟨by have := neg_abs_le (w * (a : Int)); omega_arith, le_trans (le_abs_self _) h⟩

/-- A word of the combination: `x16 + 2^64 x13 = w a + w' b + x13`, the carries signed. -/
theorem linWord_ok (s : State) (h10 : (s.gpr .x10).toNat = sgnW (s.gpr .x4)) (hm : IsMask (s.gpr .x10))
    (h11 : (s.gpr .x11).toNat = sgnW (s.gpr .x5)) (hm' : IsMask (s.gpr .x11)) (h12 : s.gpr .x12 = 0)
    (hw : |(s.gpr .x4).toInt| + |(s.gpr .x5).toInt| ≤ 2 ^ 59) (hc : |(s.gpr .x13).toInt| ≤ 2 ^ 60) :
    WP isa (.block linWord) s fun t =>
      ((t.gpr .x16).toNat : Int) + 2 ^ 64 * (t.gpr .x13).toInt =
        (s.gpr .x4).toInt * (s.gpr .x14).toNat + (s.gpr .x5).toInt * (s.gpr .x15).toNat + (s.gpr .x13).toInt ∧
      |(t.gpr .x13).toInt| ≤ 2 ^ 60 ∧ Keeps [.x13, .x14, .x15, .x16, .x17] s t := by
  rw [linWord, List.append_assoc, WP.block_append_iff]
  refine WP.mono (linMul_ok s h10 hm) fun s₁ ⟨e₁, k₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (linMla_ok s₁ (by rw [k₁.gpr _ (by decide), k₁.gpr _ (by decide)]; exact h11)
    (by rw [k₁.gpr _ (by decide)]; exact hm')) fun s₂ ⟨e₂, k₂⟩ => ?_
  rw [k₁.gpr .x5 (by decide), k₁.gpr .x15 (by decide)] at e₂
  refine WP.mono (linCarry_ok s₂ (by rw [k₂.gpr _ (by decide), k₁.gpr _ (by decide), h12])) fun t ⟨e₃, k₃⟩ => ?_
  rw [k₂.gpr .x13 (by decide), k₁.gpr .x13 (by decide)] at e₃
  obtain ⟨a1, a2⟩ := mul_bound (w := (s.gpr .x4).toInt) (s.gpr .x14).isLt
  obtain ⟨b1, b2⟩ := mul_bound (w := (s.gpr .x5).toInt) (s.gpr .x15).isLt
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  obtain hl := (t.gpr .x16).isLt
  obtain e : ((t.gpr .x16).toNat : Int) + 2 ^ 64 * (t.gpr .x13).toInt =
      (s.gpr .x4).toInt * (s.gpr .x14).toNat + (s.gpr .x5).toInt * (s.gpr .x15).toNat + (s.gpr .x13).toInt := by
    refine lin_exact (Int.natCast_nonneg _) (by omega_using [hl]) rfl ?_ (by omega_using [a1, b1, c1, hw])
      (by omega_using [a2, b2, c2, hw])
    generalize (s.gpr .x4).toInt * ((s.gpr .x14).toNat : Int) = P at *
    generalize (s.gpr .x5).toInt * ((s.gpr .x15).toNat : Int) = P' at *
    omega_using [e₁, e₂, e₃]
  refine ⟨e, abs_le.mpr ?_, ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (k₃.mono (by decide))⟩
  generalize (s.gpr .x4).toInt * ((s.gpr .x14).toNat : Int) = P at *
  generalize (s.gpr .x5).toInt * ((s.gpr .x15).toNat : Int) = P' at *
  constructor
  · omega_using [e, a1, b1, c1, hw, hl]
  · omega_using [e, a2, b2, c2, hw, hl]

/-- A load through a pointer into the working space. -/
theorem ldAt_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t r : Reg} {d : Nat}
    (hr : s.gpr r = off base d) (hd : d + 8 ≤ size) :
    WP isa (.block [.ldr .x t r 0]) s fun s' => s'.gpr t = word s.mem base d ∧ Keeps [t] s s' := by
  apply WP.of_runBlock
  have e : s.gpr r + BitVec.ofNat 64 0 = off base d := by rw [hr]; exact BitVec.add_zero _
  simp only [runBlock_cons, exec_ldr_x (s := s) (t := t) (n := r) (off := 0) (by decide)
    (by rw [e]; exact ⟨_, List.mem_append_right _ hs.wr, hs.contains hd (by decide)⟩), e, runStep_some, runBlock_nil,
    RegUpd.gpr_write_self, BitVec.setWidth_eq, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ⟨fun r' hr' => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_singleton] at hr'
  exact RegUpd.gpr_write_of_ne _ _ _ hr'

/-- A store through a pointer into the working space. -/
theorem stAt_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {t r : Reg} {d : Nat}
    (hr : s.gpr r = off base d) (hd : d + 8 ≤ size) :
    WP isa (.block [.str .x t r 0]) s fun s' => s' = { s with mem := s.mem.writeW (off base d) (s.gpr t) } := by
  apply WP.of_runBlock
  have e : s.gpr r + BitVec.ofNat 64 0 = off base d := by rw [hr]; exact BitVec.add_zero _
  simp only [runBlock_cons, exec_str_x (s := s) (t := t) (n := r) (off := 0) (by decide)
    (by rw [e]; exact ⟨_, hs.wr, hs.contains hd (by decide)⟩), e, runStep_some, runBlock_nil, Option.some.injEq,
    exists_eq_left']

/-- The pointers and the count stepped. -/
theorem linNext_ok (s : State) {base : Addr} {x y T j : Nat} (h2 : s.gpr .x2 = off base x) (h3 : s.gpr .x3 = off base y)
    (h8 : s.gpr .x8 = off base T) (h9 : s.gpr .x9 = BitVec.ofNat 64 j) (hj : 1 ≤ j) :
    WP isa (.block [.addImm .x .x2 .x2 8, .addImm .x .x3 .x3 8, .addImm .x .x8 .x8 8, .subImm .x .x9 .x9 1]) s fun t =>
      t.gpr .x2 = off base (x + 8) ∧ t.gpr .x3 = off base (y + 8) ∧ t.gpr .x8 = off base (T + 8) ∧
      t.gpr .x9 = BitVec.ofNat 64 (j - 1) ∧ Keeps [.x2, .x3, .x8, .x9] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', show (8 : Nat) < 4096 by decide,
    show (1 : Nat) < 4096 by decide, h2, h3, h8, h9]
  refine ⟨Offset.add_add base x 8, Offset.add_add base y 8, Offset.add_add base T 8, ?_,
    ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Size.bits]
    omega_using [hj]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_write, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]

/-- The next word of a combination. -/
theorem lin_arith {W A c w X w' Y l c' a b : Int} (e : W + A * c = w * X + w' * Y)
    (e' : l + 2 ^ 64 * c' = w * a + w' * b + c) :
    W + A * l + A * 2 ^ 64 * c' = w * (X + A * a) + w' * (Y + A * b) := by
  linear_combination e + A * e'

/-- What `linFn` keeps from its entry `s` through its loop, with `j` words of `L` left. -/
structure LinInv (base : Addr) (size T x y L : Nat) (s : State) (j : Nat) (t : State) : Prop where
  x2 : t.gpr .x2 = off base (x + 8 * (L - j))
  x3 : t.gpr .x3 = off base (y + 8 * (L - j))
  x8 : t.gpr .x8 = off base (T + 8 * (L - j))
  x9 : t.gpr .x9 = BitVec.ofNat 64 j
  x10 : (t.gpr .x10).toNat = sgnW (s.gpr .x4)
  m10 : IsMask (t.gpr .x10)
  x11 : (t.gpr .x11).toNat = sgnW (s.gpr .x5)
  m11 : IsMask (t.gpr .x11)
  c : |(t.gpr .x13).toInt| ≤ 2 ^ 60
  eq : (wordsVal t.mem base T (L - j) : Int) + 2 ^ (64 * (L - j)) * (t.gpr .x13).toInt =
    (s.gpr .x4).toInt * wordsVal s.mem base x (L - j) + (s.gpr .x5).toInt * wordsVal s.mem base y (L - j)
  keep : KeepRegs linRegs s t
  out : Outside base T (8 * (L - j)) s.mem t.mem

/-- A word of the loop. -/
theorem linStep_ok {s : State} {base : Addr} {size T x y L j : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    (hw : |(s.gpr .x4).toInt| + |(s.gpr .x5).toInt| ≤ 2 ^ 59) (hx : x + 8 * L ≤ size) (hy : y + 8 * L ≤ size)
    (hT : T + 8 * L ≤ size) (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hj : 1 ≤ j) (hjL : j ≤ L) {t : State} (I : LinInv base size T x y L s j t) :
    WP isa (.block linStep) t fun u => LinInv base size T x y L s (j - 1) u := by
  have hn := hs.nowrap
  obtain ⟨i, rfl⟩ : ∃ i, L = i + j := ⟨L - j, by omega_using [hjL]⟩
  obtain ⟨a2, a3, a8, a9, a10, b10, a11, b11, ac, ae, ak, ao⟩ := I
  rw [Nat.add_sub_cancel] at a2 a3 a8 ae ao
  obtain ht := hs.of_keepRegs ak (by decide)
  rw [show linStep = [.ldr .x .x14 .x2 0] ++ ([.ldr .x .x15 .x3 0] ++ (linWord ++ ([.str .x .x16 .x8 0] ++
    [.addImm .x .x2 .x2 8, .addImm .x .x3 .x3 8, .addImm .x .x8 .x8 8, .subImm .x .x9 .x9 1]))) from rfl,
    WP.block_append_iff]
  refine WP.mono (ldAt_ok ht a2 (by omega_using [hx, hj])) fun s₁ ⟨l₁, k₁⟩ => ?_
  obtain h₁ := ht.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ldAt_ok h₁ (t := .x15) (d := y + 8 * i) (by rw [k₁.gpr _ (by decide)]; exact a3) (by omega_using [hy, hj]))
    fun s₂ ⟨l₂, k₂⟩ => ?_
  obtain h₂ := h₁.of_keeps k₂ (by decide)
  have K : Keeps [.x14, .x15] t s₂ := (k₁.mono (by decide)).trans (k₂.mono (by decide))
  have g : ∀ r ∉ [Reg.x14, .x15], s₂.gpr r = t.gpr r := K.gpr
  obtain e4 : s₂.gpr .x4 = s.gpr .x4 := by rw [g _ (by decide), ak.gpr _ (by decide)]
  obtain e5 : s₂.gpr .x5 = s.gpr .x5 := by rw [g _ (by decide), ak.gpr _ (by decide)]
  rw [WP.block_append_iff]
  refine WP.mono (linWord_ok s₂ (by rw [g _ (by decide), e4]; exact a10) (by rw [g _ (by decide)]; exact b10)
    (by rw [g _ (by decide), e5]; exact a11) (by rw [g _ (by decide)]; exact b11)
    (by rw [g _ (by decide), ak.gpr _ (by decide), h12]) (by rw [e4, e5]; exact hw)
    (by rw [g _ (by decide)]; exact ac)) fun s₃ ⟨e₃, c₃, k₃⟩ => ?_
  obtain h₃ := h₂.of_keeps k₃ (by decide)
  rw [e4, e5, k₂.gpr .x14 (by decide), l₁, l₂, k₁.mem, g .x13 (by decide), word_out ao (by omega_using [hTx, hj]) (by omega_using [hx, hn, hj]),
    word_out ao (by omega_using [hTy, hj]) (by omega_using [hy, hn, hj])] at e₃
  rw [WP.block_append_iff]
  refine WP.mono (stAt_ok h₃ (t := .x16) (d := T + 8 * i) (by rw [k₃.gpr _ (by decide), g _ (by decide)]; exact a8)
    (by omega_using [hT, hj])) fun s₄ et => ?_
  obtain g₄ : s₄.gpr = s₃.gpr := by rw [et]
  obtain m₄ : s₄.mem = t.mem.writeW (off base (T + 8 * i)) (s₃.gpr .x16) := by rw [et, k₃.mem, K.mem]
  obtain Oj := writeW_outside t.mem base (d := T + 8 * i) (s₃.gpr .x16) (by omega_using [hT, hn, hj])
  have G : ∀ r ∉ [Reg.x13, .x14, .x15, .x16, .x17], s₄.gpr r = t.gpr r := fun r hr => by
    rw [g₄, k₃.gpr r hr, g r (fun h => hr (by revert h; simp; rintro (rfl | rfl) <;> simp))]
  refine WP.mono (linNext_ok s₄ (base := base) (x := x + 8 * i) (y := y + 8 * i) (T := T + 8 * i) (by rw [G _ (by decide)]; exact a2) (by rw [G _ (by decide)]; exact a3)
    (by rw [G _ (by decide)]; exact a8) (by rw [G _ (by decide)]; exact a9) hj) fun u ⟨u2, u3, u8, u9, ku⟩ => ?_
  have ei : i + j - (j - 1) = i + 1 := by omega_using [hj]
  have mu : u.mem = t.mem.writeW (off base (T + 8 * i)) (s₃.gpr .x16) := by rw [ku.mem, m₄]
  have u13 : u.gpr .x13 = s₃.gpr .x13 := by rw [ku.gpr _ (by decide), g₄]
  refine ⟨by rw [ei]; exact u2, by rw [ei]; exact u3, by rw [ei]; exact u8, u9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ku.gpr _ (by decide), G _ (by decide)]; exact a10
  · rw [ku.gpr _ (by decide), G _ (by decide)]; exact b10
  · rw [ku.gpr _ (by decide), G _ (by decide)]; exact a11
  · rw [ku.gpr _ (by decide), G _ (by decide)]; exact b11
  · rw [u13]; exact c₃
  · rw [ei, u13, mu, wordsVal_succ_top, word_writeW_self, Oj.wordsVal (by omega_using []) (by omega_using [hT, hn, hj]),
      wordsVal_succ_top s.mem, wordsVal_succ_top s.mem, show (2 : Int) ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 by
        rw [Nat.mul_add, pow_add]]
    push_cast
    exact lin_arith ae e₃
  · refine ak.trans ⟨fun r hr => ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [ku.gpr r (by simp [hr]), G r (by simp [hr])]
    · rw [ku.rd, et]; exact k₃.rd.trans K.rd
    · rw [ku.wr, et]; exact k₃.wr.trans K.wr
    · rw [ku.sp, et]; exact k₃.sp.trans K.sp
  · rw [ei]
    intro a ha
    rw [mu, Oj a (by omega_using [ha]), ao a (by omega_using [ha])]

theorem linHead_ok (s : State) (h12 : s.gpr .x12 = 0) : WP isa (.block linHead) s fun t =>
    (t.gpr .x10).toNat = sgnW (s.gpr .x4) ∧ IsMask (t.gpr .x10) ∧ (t.gpr .x11).toNat = sgnW (s.gpr .x5) ∧
      IsMask (t.gpr .x11) ∧ t.gpr .x13 = 0 ∧ Keeps [.x10, .x11, .x13] s t := by
  rw [linHead, List.append_assoc, WP.block_append_iff]
  refine WP.mono (maskOf_ok s (d := .x10) (r := .x4) h12 (by decide)) fun s₁ ⟨g₁, m₁, k₁, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (maskOf_ok s₁ (d := .x11) (r := .x5) (by rw [k₁.gpr _ (by decide), h12]) (by decide))
    fun s₂ ⟨g₂, m₂, k₂, _⟩ => ?_
  refine WP.mono (movzI_ok s₂ .x13 0) fun t ⟨c, k⟩ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k.gpr _ (by decide), k₂.gpr _ (by decide)]; exact g₁
  · rw [k.gpr _ (by decide), k₂.gpr _ (by decide)]; exact m₁
  · rw [k.gpr _ (by decide), g₂, k₁.gpr _ (by decide)]
  · rw [k.gpr _ (by decide)]; exact m₂
  · rw [c]; rfl
  · exact ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (k.mono (by decide))

/-- The combination, in place. -/
theorem invLinFn_ok {s : State} {base : Addr} {size T x y L : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    (hw : |(s.gpr .x4).toInt| + |(s.gpr .x5).toInt| ≤ 2 ^ 59) (hL : 1 ≤ L) (hL' : L < 2 ^ 16) (hx : x + 8 * L ≤ size)
    (hy : y + 8 * L ≤ size) (hT : T + 8 * L ≤ size) (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T)
    (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T) (h2 : s.gpr .x2 = off base x) (h3 : s.gpr .x3 = off base y)
    (h8 : s.gpr .x8 = off base T) (h9 : s.gpr .x9 = BitVec.ofNat 64 L) :
    WP isa linFn s fun t =>
      (wordsVal t.mem base T L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((s.gpr .x4).toInt * wordsVal s.mem base x L + (s.gpr .x5).toInt * wordsVal s.mem base y L) %
          ((2 ^ (64 * L) : Nat) : Int) ∧
      KeepRegs linRegs s t ∧ Outside base T (8 * L) s.mem t.mem := by
  refine WP.seq (WP.mono (linHead_ok s h12) fun s₁ ⟨a10, b10, a11, b11, z, k⟩ => ?_)
  refine countLoopR_ok (n := L) (by omega_using [hL']) (Inv := fun j t => LinInv base size T x y L s j t)
    (fun j t h1 h2 I => WP.mono (linStep_ok hs h12 hw hx hy hT hTx hTy h1 h2 I) fun u I => ⟨I, I.x9⟩) (fun t I => ?_) hL ?_
  · obtain ⟨-, -, -, -, -, -, -, -, -, e, k, o⟩ := I
    rw [Nat.sub_zero] at e o
    refine ⟨?_, k, o⟩
    rw [← e]; push_cast
    rw [Int.add_mul_emod_self_left]
  · refine ⟨?_, ?_, ?_, ?_, a10, b10, a11, b11, ?_, ?_, (Keeps.regs k).mono (by decide), ?_⟩
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h2
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h3
    · rw [Nat.sub_self, k.gpr _ (by decide)]; exact h8
    · rw [k.gpr _ (by decide)]; exact h9
    · rw [z]; decide
    · rw [Nat.sub_self, z]; simp [wordsVal]
    · rw [k.mem]; exact Outside.refl _ _ _ _

private theorem linCall_inl : (linked .v31 (.call "vg_inv_lin" linFn)).inl.nrm = (linFn : Prog isa).nrm := by kernel_rfl
private theorem linCall_dirty : Dirty.okK [(.v31, 0)] (linked .v31 (.call "vg_inv_lin" linFn)) = true := by kernel_rfl

/-- `r = x0 + o`. -/
theorem ptrTo_ok (s : State) (r : Reg) {base : Addr} (h0 : s.gpr .x0 = base) (hr : r ≠ .x0) {o : Nat} (ho : o < 2 ^ 16) :
    WP isa (.block (ptrTo r o)) s fun t => t.gpr r = off base o ∧ Keeps [r] s t := by
  unfold ptrTo
  split
  · rename_i h
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq, h,
      ↓reduceIte, Option.some.injEq, exists_eq_left', h0]
    refine ⟨trivial, ⟨fun r' hr' => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_singleton] at hr'
    exact RegUpd.gpr_write_of_ne _ _ _ hr'
  · rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movzI_ok s r (BitVec.ofNat 16 o)) fun s₁ ⟨c, k⟩ => ?_
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write_self, BitVec.setWidth_eq,
      Option.some.injEq, exists_eq_left']
    refine ⟨?_, ⟨fun r' hr' => ?_, k.mem, k.rd, k.wr, k.sp⟩⟩
    · rw [c, k.gpr _ (by simpa using hr.symm), h0, BitVec.add_comm]
      refine congrArg (base + ·) (BitVec.eq_of_toNat_eq ?_)
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [ho]
    · simp only [List.mem_singleton] at hr'
      exact (RegUpd.gpr_write_of_ne _ _ _ hr').trans (k.gpr _ (by simpa using hr'))

theorem swapRows_ok (s : State) : WP isa (.block swapRows) s fun t =>
    t.gpr .x4 = s.gpr .x6 ∧ t.gpr .x5 = s.gpr .x7 ∧ t.gpr .x6 = s.gpr .x4 ∧ t.gpr .x7 = s.gpr .x5 ∧
      Keeps [.x4, .x5, .x6, .x7, .x16, .x17] s t := by
  apply WP.of_runBlock
  simp only [swapRows, runBlock_cons, runStep_some, runBlock_nil, exec, read_x, RegUpd.gpr_write, BitVec.setWidth_eq,
    reduceCtorEq, ↓reduceIte, Option.some.injEq, exists_eq_left', BitVec.or_self]
  refine ⟨trivial, trivial, trivial, trivial, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_write, hr, ↓reduceIte]

/-- A row of the matrix. -/
def rowW (sw : Bool) : Reg := if sw then .x6 else .x4
def rowW' (sw : Bool) : Reg := if sw then .x7 else .x5

theorem rowSel_ok (sw : Bool) (s : State) : WP isa (.block (rowSel sw)) s fun t =>
    t.gpr .x4 = s.gpr (rowW sw) ∧ t.gpr .x5 = s.gpr (rowW' sw) ∧ t.gpr (rowW sw) = s.gpr .x4 ∧
      t.gpr (rowW' sw) = s.gpr .x5 ∧
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], r ≠ rowW sw → r ≠ rowW' sw → r ≠ .x4 → r ≠ .x5 → t.gpr r = s.gpr r) ∧
      Keeps [.x4, .x5, .x6, .x7, .x16, .x17] s t := by
  cases sw
  · exact WP.block_nil ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  · refine WP.mono (swapRows_ok s) fun t ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, fun r hr h1 h2 h3 h4 => ?_, k⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact absurd rfl h1
    · exact absurd rfl h2

/-- `[T] = u [x] + v [y]` modulo `2^(64 L)`, for a row of the matrix, called. -/
theorem linP_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0) (sw : Bool)
    (hw : |(s.gpr (rowW sw)).toInt| + |(s.gpr (rowW' sw)).toInt| ≤ 2 ^ 59)
    {T x y L : Nat} (hL : 1 ≤ L) (hx : x + 8 * L ≤ size) (hy : y + 8 * L ≤ size)
    (hT : T + 8 * L ≤ size) (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T) :
    WP isa (linP sw T x y L) s fun t =>
      (wordsVal t.mem base T L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
        ((s.gpr (rowW sw)).toInt * wordsVal s.mem base x L + (s.gpr (rowW' sw)).toInt * wordsVal s.mem base y L) %
          ((2 ^ (64 * L) : Nat) : Int) ∧
      KeepRegs linRegs s t ∧ Outside base T (8 * L) s.mem t.mem := by
  have hen := hs.enc
  refine WP.seq (WP.mono (rowSel_ok sw s) fun s₁ ⟨a4, a5, aw, aw', ao, k₁⟩ => ?_)
  obtain h₁ := hs.of_keeps k₁ (by decide)
  refine WP.seq ?_
  rw [linArgs, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₁ .x2 h₁.x0 (by decide) (o := x) (by omega_using [hx, hen])) fun s₂ ⟨b2, k₂⟩ => ?_
  obtain h₂ := h₁.of_keeps k₂ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₂ .x3 h₂.x0 (by decide) (o := y) (by omega_using [hy, hen])) fun s₃ ⟨b3, k₃⟩ => ?_
  obtain h₃ := h₂.of_keeps k₃ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ptrTo_ok s₃ .x8 h₃.x0 (by decide) (o := T) (by omega_using [hT, hen])) fun s₄ ⟨b8, k₄⟩ => ?_
  obtain h₄ := h₃.of_keeps k₄ (by decide)
  refine WP.mono (movzI_ok s₄ .x9 (BitVec.ofNat 16 L)) fun s₅ ⟨b9, k₅⟩ => ?_
  obtain h₅ := h₄.of_keeps k₅ (by decide)
  have K : Keeps [.x2, .x3, .x8, .x9] s₁ s₅ := (((k₂.mono (by decide)).trans (k₃.mono (by decide))).trans
    (k₄.mono (by decide))).trans (k₅.mono (by decide))
  obtain m₅ : s₅.mem = s.mem := by rw [K.mem, k₁.mem]
  obtain w4 : s₅.gpr .x4 = s.gpr (rowW sw) := by rw [K.gpr _ (by decide), a4]
  obtain w5 : s₅.gpr .x5 = s.gpr (rowW' sw) := by rw [K.gpr _ (by decide), a5]
  refine WP.seq (WP.mono (WP.of_inlK _ linCall_inl linCall_dirty (invLinFn_ok (L := L) (T := T) (x := x) (y := y) h₅
    (by rw [K.gpr _ (by decide), k₁.gpr _ (by decide), h12]) (by rw [w4, w5]; exact hw) hL (by omega_using [hT, hen]) hx hy hT
    hTx hTy (by rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide), k₃.gpr _ (by decide)]; exact b2)
    (by rw [k₅.gpr _ (by decide), k₄.gpr _ (by decide)]; exact b3) (by rw [k₅.gpr _ (by decide)]; exact b8)
    (by
      rw [b9]
      refine BitVec.eq_of_toNat_eq ?_
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega_using [hT, hen])))
    fun s₆ ⟨s', ⟨e', k', O'⟩, he, hx30⟩ => ?_)
  have g₆ : ∀ r ∉ linRegs, s₆.gpr r = s₅.gpr r := fun r hr => by
    by_cases h30 : r = .x30
    · rw [h30]; exact hx30
    · rw [he.gpr r (fun e => hr (e ▸ by decide)) (fun e => hr (e ▸ by decide)) h30]; exact k'.gpr r hr
  refine WP.mono (rowSel_ok sw s₆) fun t ⟨c4, c5, cw, cw', co, k₇⟩ => ⟨?_, ⟨fun r hr => ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [k₇.mem, he.mem, e', w4, w5, m₅]
  · by_cases hm : r ∈ [Reg.x4, .x5, .x6, .x7]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      have q : ∀ r ∈ [Reg.x4, .x5, .x6, .x7], s₆.gpr r = s₁.gpr r := fun r hr => by
        rw [g₆ r (by revert r; decide), K.gpr r (by revert r; decide)]
      cases sw
      · rcases hm with rfl | rfl | rfl | rfl
        · exact c4.trans ((q .x4 (by decide)).trans a4)
        · exact c5.trans ((q .x5 (by decide)).trans a5)
        · exact (co .x6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((q .x6 (by decide)).trans
            (ao .x6 (by decide) (by decide) (by decide) (by decide) (by decide)))
        · exact (co .x7 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((q .x7 (by decide)).trans
            (ao .x7 (by decide) (by decide) (by decide) (by decide) (by decide)))
      · rcases hm with rfl | rfl | rfl | rfl
        · exact c4.trans ((q .x6 (by decide)).trans aw)
        · exact c5.trans ((q .x7 (by decide)).trans aw')
        · exact cw.trans ((q .x4 (by decide)).trans a4)
        · exact cw'.trans ((q .x5 (by decide)).trans a5)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr hm
      rw [k₇.gpr r (by simp [hr, hm]), g₆ r (by simp [hr]), K.gpr r (by simp [hr]), k₁.gpr r (by simp [hr, hm])]
  · rw [k₇.rd, he.rd, k'.rd, K.rd, k₁.rd]
  · rw [k₇.wr, he.wr, k'.wr, K.wr, k₁.wr]
  · rw [k₇.sp, he.sp, k'.sp, K.sp, k₁.sp]
  · rw [k₇.mem, he.mem, ← m₅]; exact O'

/-! ## The shift -/

/-- `[dst] = y / 2^59` modulo `2^(64 L)`, for `[src] ≡ y` with `|y| < 2^(64 L - 1)`
a multiple of `2^59`. -/
theorem shrM_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {dst src L : Nat} (hL : 1 ≤ L)
    (hsrc : src + 8 * L ≤ size) (hs8 : src % 8 = 0) (hdst : dst + 8 * L ≤ size) (hd8 : dst % 8 = 0)
    (hsep : dst + 8 * L ≤ src ∨ src + 8 * L ≤ dst) {y z : Int}
    (hy : (wordsVal s.mem base src L : Int) % ((2 ^ (64 * L) : Nat) : Int) = y % ((2 ^ (64 * L) : Nat) : Int))
    (hy1 : -((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int) ≤ y) (hy2 : y < ((2 ^ (64 * (L - 1)) * 2 ^ 63 : Nat) : Int))
    (hz : y = 2 ^ 59 * z) :
    WP isa (.block (shr59 dst src L)) s fun t =>
      (wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) = z % ((2 ^ (64 * L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9] s t ∧ Outside base dst (8 * L) s.mem t.mem := by
  refine WP.mono (shr59_ok hs h12 hL hsrc hs8 hdst hd8 hsep) fun t ⟨e, k, O⟩ => ⟨?_, k, O⟩
  obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega_using [hL]⟩
  simp only [Nat.add_sub_cancel] at hy1 hy2 ⊢
  obtain hQ : 2 ^ (64 * (j + 1)) = 2 * (2 ^ (64 * j) * 2 ^ 63) := by
    rw [pow64_succ, show (2 : Nat) ^ 64 = 2 * 2 ^ 63 from rfl]; ring
  rw [sext, Nat.add_sub_cancel, sgnW_top, hQ] at e
  rw [hQ] at hy ⊢
  exact Divstep.shr_nat (c := 2 ^ 59) (B := 2 ^ 64) rfl rfl (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (by have := wordsVal_lt s.mem base src (j + 1); rw [hQ] at this; exact this) hy hy1 hy2 hz e

theorem modOk_out {M : Mod} {size p : Nat} {mem mem' : Mem} {base : Addr} (hM : ModOkA M size p mem base) {o len : Nat}
    (hO : Outside base o len mem mem') (hsep : o + len ≤ M.mo ∨ M.mo + 8 * M.n ≤ o) (hn : base.toNat + size ≤ 2 ^ 64) :
    ModOkA M size p mem' base :=
  ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep, by rw [hO.wordsVal (by omega_using [hsep]) (by have := hM.mo; omega_using [hn, this])]; exact hM.val,
    hM.inv, hM.red, hM.call⟩

/-- Half a batch's update of `f`, `g`: `[dst] = (u f + v g) / 2^59` (`L` words, signed). -/
theorem fHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {u v : Int} (hu : s.gpr w = BitVec.ofInt 64 u) (hv : s.gpr w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst L : Nat} (hL : 2 ≤ L) (hx : x + 8 * L ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * L ≤ size)
    (hy8 : y % 8 = 0) (hT : T + 8 * L ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * L ≤ size) (hd8 : dst % 8 = 0)
    (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hdT : dst + 8 * L ≤ T ∨ T + 8 * L ≤ dst) {p : Nat} {f g : Int}
    (hf : (wordsVal s.mem base x L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base y L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1))) (hdiv : 2 ^ 59 ∣ u * f + v * g) :
    WP isa (.block ((maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y L L) ++ shr59 dst T L)) s
      fun t =>
        (wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
          ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
        KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧ Unch base [(T, 8 * L), (dst, 8 * L)] s.mem t.mem := by
  have hn := hs.nowrap
  rw [WP.block_append_iff]
  refine WP.mono (linM_ok hs h12 hw hw' (k := L) (K := L) (by omega_using [hL]) (Nat.le_refl _) hL (by omega_using []) hx hx8 hy hy8
    hT hT8 hTx hTy) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), Divstep.cong_comb hf hg] at e₁
  obtain ⟨b1, b2⟩ := Divstep.comb_range (A := 2 ^ (64 * (L - 1))) huv hfb hgb hp
  refine WP.mono (shrM_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) (dst := dst) (src := T) (by omega_using [hL]) hT hT8 hd hd8
    hdT e₁ b1 b2 (Int.mul_ediv_cancel' hdiv).symm) fun t ⟨e, k, O⟩ =>
      ⟨e, k₁.trans (k.mono (by decide)), (O₁.unch.trans O.unch).mono fun w hw => by simpa using hw⟩

/-- Half a batch's update of `f`, `g`: `[dst] = (u f + v g) / 2^59` (`L` words, signed). -/
theorem fHalfP_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (h12 : s.gpr .x12 = 0)
    (sw : Bool)
    {u v : Int} (hu : s.gpr (rowW sw) = BitVec.ofInt 64 u) (hv : s.gpr (rowW' sw) = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst L : Nat} (hL : 2 ≤ L) (hx : x + 8 * L ≤ size) (hy : y + 8 * L ≤ size) (hT : T + 8 * L ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * L ≤ size) (hd8 : dst % 8 = 0)
    (hTx : T + 8 * L ≤ x ∨ x + 8 * L ≤ T) (hTy : T + 8 * L ≤ y ∨ y + 8 * L ≤ T)
    (hdT : dst + 8 * L ≤ T ∨ T + 8 * L ≤ dst) {p : Nat} {f g : Int}
    (hf : (wordsVal s.mem base x L : Int) % ((2 ^ (64 * L) : Nat) : Int) = f % ((2 ^ (64 * L) : Nat) : Int))
    (hg : (wordsVal s.mem base y L : Int) % ((2 ^ (64 * L) : Nat) : Int) = g % ((2 ^ (64 * L) : Nat) : Int))
    (hfb : |f| ≤ p) (hgb : |g| ≤ p) (hp : p < 2 ^ (64 * (L - 1))) (hdiv : 2 ^ 59 ∣ u * f + v * g) :
    WP isa (.seq (linP sw T x y L) (.block (shr59 dst T L))) s
      fun t =>
        (wordsVal t.mem base dst L : Int) % ((2 ^ (64 * L) : Nat) : Int) =
          ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * L) : Nat) : Int) ∧
        KeepRegs linRegs s t ∧ Unch base [(T, 8 * L), (dst, 8 * L)] s.mem t.mem := by
  have hn := hs.nowrap
  refine WP.seq (WP.mono (linP_ok hs h12 sw (by
      rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
        Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv)]
      exact huv) (by omega_using [hL]) hx hy hT hTx hTy) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), Divstep.cong_comb hf hg] at e₁
  obtain ⟨b1, b2⟩ := Divstep.comb_range (A := 2 ^ (64 * (L - 1))) huv hfb hgb hp
  refine WP.mono (shrM_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) (dst := dst) (src := T) (by omega_using [hL]) hT hT8 hd hd8
    hdT e₁ b1 b2 (Int.mul_ediv_cancel' hdiv).symm) fun t ⟨e, k, O⟩ =>
      ⟨e, k₁.trans (k.mono (by decide)), (O₁.unch.trans O.unch).mono fun w hw => by simpa using hw⟩

/-- Half a batch's update of `a`, `b`: `[dst] = mred (u a + v b)` (`n` words). -/
theorem abHalf_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0)
    {w w' : Reg} (hw : w ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    (hw' : w' ∉ [Reg.x0, .x2, .x3, .x8, .x9, .x10, .x12, .x16, .x17])
    {u v : Int} (hu : s.gpr w = BitVec.ofInt 64 u) (hv : s.gpr w' = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst : Nat} (hx : x + 8 * M.n ≤ size) (hx8 : x % 8 = 0) (hy : y + 8 * M.n ≤ size)
    (hy8 : y % 8 = 0) (hT : T + 8 * (M.n + 2) ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * M.n ≤ size)
    (hd8 : dst % 8 = 0) (hTx : T + 8 * (M.n + 2) ≤ x ∨ x + 8 * M.n ≤ T) (hTy : T + 8 * (M.n + 2) ≤ y ∨ y + 8 * M.n ≤ T)
    (hdT : dst + 8 * M.n ≤ T ∨ T + 8 * (M.n + 2) ≤ dst) (hTm : T + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ T)
    {a b : Int} (ha : (wordsVal s.mem base x M.n : Int) = a) (hb : (wordsVal s.mem base y M.n : Int) = b)
    (ha0 : |a| ≤ p) (hb0 : |b| ≤ p) :
    WP isa (.block ((maskOf .x16 w ++ maskOf .x17 w' ++ lin w w' .x16 .x17 T x y M.n (M.n + 1)) ++ mredC M dst T)) s
      fun t =>
        (wordsVal t.mem base dst M.n : Int) = Divstep.mred p M.minv.toNat (u * a + v * b) ∧
        KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
        Unch base [(T, 8 * (M.n + 2)), (dst, 8 * M.n)] s.mem t.mem := by
  have hn := hs.nowrap
  have hn0 := hM.n0
  rw [WP.block_append_iff]
  refine WP.mono (linM_ok hs h12 hw hw' (k := M.n) (K := M.n + 1) (by omega_using [hn0]) (by omega_using []) (by omega_using [hn0]) (by omega_using []) hx hx8
    hy hy8 (by omega_using [hT]) hT8 (by omega_using [hTx]) (by omega_using [hTy])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), ha, hb] at e₁
  obtain hM₁ := modOk_out hM O₁ (by omega_using [hTm]) hn
  obtain hT' : |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := by
    have := Divstep.comb_le huv ha0 hb0
    exact le_trans this (Int.mul_le_mul_of_nonneg_right (by omega_using []) (Int.natCast_nonneg _))
  refine WP.mono (mredC_ok hs₁ hM₁ hmo8 (by rw [k₁.gpr _ (by decide), h12]) hT hT8 hd hd8 hTm hdT hT' e₁)
    fun t ⟨e, k, m₁, Ot, Od⟩ => ⟨e, k₁.trans k, ?_⟩
  exact ((O₁.mono (n' := 8 * (M.n + 2)) (Nat.le_refl _) (by omega_using [])).unch.trans (Ot.unch.trans Od.unch)).mono
    fun w hw => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h <;> simp [h]

/-! ## A batch -/

/-- The update of `f`, `g`, staged in `[nf]`, `[ng]`, through `[t]`. -/
abbrev fgCodeAt (P : InvCfg) (nf ng t : Nat) : List Instr :=
  ((maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 t P.sF P.sG P.L P.L) ++ shr59 nf t P.L) ++
  (((maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 t P.sF P.sG P.L P.L) ++ shr59 ng t P.L) ++
  (copyW P.sF nf P.L ++ copyW P.sG ng P.L))

/-- The update of `f`, `g`. -/
abbrev fgCode (P : InvCfg) : List Instr := fgCodeAt P P.sNF P.sNG P.sT

/-- The update of `a`, `b`. -/
abbrev abCode (P : InvCfg) : List Instr :=
  ((maskOf .x16 .x4 ++ maskOf .x17 .x5 ++ lin .x4 .x5 .x16 .x17 P.sT P.sA P.sB P.M.n (P.M.n + 1)) ++
    mredC P.M P.sNF P.sT) ++
  (((maskOf .x16 .x6 ++ maskOf .x17 .x7 ++ lin .x6 .x7 .x16 .x17 P.sT P.sA P.sB P.M.n (P.M.n + 1)) ++
    mredC P.M P.sB P.sT) ++ copyW P.sA P.sNF P.M.n)

theorem update_eq (P : InvCfg) :
    (.movz .x .x12 0 0 :: P.fgUpdate) ++ P.abUpdate = ([.movz .x .x12 0 0] : List Instr) ++ (fgCode P ++ abCode P) := by
  simp only [fgCode, abCode, InvCfg.fgUpdate, InvCfg.fgUpdateAt, InvCfg.abUpdate, InvCfg.L, List.append_assoc, List.cons_append,
    List.nil_append]

theorem Unch.wv2 {base : Addr} {a b : Nat × Nat} {m m' : Mem} (h : Unch base [a, b] m m') {d k : Nat}
    (h1 : d + 8 * k ≤ a.1 ∨ a.1 + a.2 ≤ d) (h2 : d + 8 * k ≤ b.1 ∨ b.1 + b.2 ≤ d) (hd : d + 8 * k ≤ 2 ^ 64) :
    wordsVal m' base d k = wordsVal m base d k :=
  h.wordsVal (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact h1
    · exact h2) hd

/-- A batch's words: `59` packed divsteps from the low words of `f`, `g`
leave `d` and the matrix in `x1`, `x4`–`x7`. -/
theorem words_ok {D : Prog isa} (hD : DivOk D) {P : InvCfg} {base : Addr} {size : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    {I : Divstep.IState} (hI : IInv P base I s) (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1)
    {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64) (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa (.block P.batchStart) s fun s₁ => WP isa D s₁ fun t =>
      let m := Divstep.msteps 59 (Divstep.MSt.init I.d I.f I.g)
      t.gpr .x1 = BitVec.ofInt 64 m.d ∧ t.gpr .x4 = BitVec.ofInt 64 m.u ∧ t.gpr .x5 = BitVec.ofInt 64 m.v ∧
      t.gpr .x6 = BitVec.ofInt 64 m.q ∧ t.gpr .x7 = BitVec.ofInt 64 m.r ∧
      t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧ t.mem = s.mem ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t := by
  obtain ⟨eL, eF, eG, -, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  refine WP.mono (batchStart_ok hs (by omega_using [eF, n4, htbl]) (by omega_using [eF, htbl8]) (by omega_using [eG, n4, htbl]) (by omega_using [eG, htbl8]) hj hj' h19)
    fun s₁ ⟨c19, _, _, c2, c3, _, _, _, _, m₁, k₁⟩ => ?_
  obtain hdvd : ((2 : Int) ^ 64) ∣ ((2 ^ (64 * P.L) : Nat) : Int) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_dvd_pow 2 (by omega_using [eL])
  obtain low : ∀ (m : Mem) (d : Nat), ((word m base d).toNat : Int) % 2 ^ 64 =
      (wordsVal m base d P.L : Int) % 2 ^ 64 := fun m d => by
    rw [eL, wordsVal]; push_cast; rw [Int.add_mul_emod_self_left]
  refine WP.mono (hD s₁ (g := I.g) hd hf1 (by rw [k₁.gpr _ (by decide)]; exact hI.d)
    (by rw [c2, low, ← Int.emod_emod_of_dvd _ hdvd, hI.f, Int.emod_emod_of_dvd _ hdvd])
    (by rw [c3, low, ← Int.emod_emod_of_dvd _ hdvd, hI.g, Int.emod_emod_of_dvd _ hdvd]))
    fun t ⟨hD, hU, hV, hQ, hR, k₂⟩ => ?_
  exact ⟨hD, hU, hV, hQ, hR, by rw [k₂.gpr _ (by decide), c19], by rw [k₂.mem, m₁],
    (k₁.mono (by decide)).trans ((Keeps.regs k₂).mono (by decide))⟩

/-- A batch's update of `f`, `g`, by the matrix in `x4`–`x7`, staged in `[nf]`, `[ng]`
through `[t]`, past `g` in the table. -/
theorem fgUpdAt_ok {P : InvCfg} {nf ng t : Nat} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hnf : P.sG + 8 * P.L ≤ nf) (hng : nf + 8 * P.L ≤ ng) (htt : ng + 8 * P.L ≤ t)
    (hte : t + 8 * P.L ≤ P.tbl + 9 * (8 * P.M.n)) (hnf8 : nf % 8 = 0) (hng8 : ng % 8 = 0) (ht8 : t % 8 = 0)
    (hp : p < 2 ^ (64 * P.M.n)) (h12 : s.gpr .x12 = 0) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block (fgCodeAt P nf ng t)) s fun t' =>
      (wordsVal t'.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t'.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t' ∧
      Unch base [(t, 8 * P.L), (nf, 8 * P.L), (ng, 8 * P.L), (P.sF, 8 * P.L), (P.sG, 8 * P.L)] s.mem t'.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, -, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs h12 (w := .x4) (w' := .x5) (by decide) (by decide) h4 h5 huv
    (T := t) (x := P.sF) (y := P.sG) (dst := nf) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    hF hG hf hg hp' hdf) fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rF : wordsVal s₁.mem base P.sF P.L = wordsVal s.mem base P.sF P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sF + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sF + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  obtain rG : wordsVal s₁.mem base P.sG P.L = wordsVal s.mem base P.sG P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sG + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sG + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  rw [WP.block_append_iff]
  refine WP.mono (fHalf_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) (w := .x6) (w' := .x7) (by decide) (by decide)
    (by rw [k₁.gpr _ (by decide)]; exact h6) (by rw [k₁.gpr _ (by decide)]; exact h7) hqr
    (T := t) (x := P.sF) (y := P.sG) (dst := ng) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by rw [rF]; exact hF) (by rw [rG]; exact hG) hf hg hp' hdg) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base nf P.L = wordsVal s₁.mem base nf P.L :=
    Unch.wv2 U₂ (Or.inl (show nf + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show nf + 8 * P.L ≤ ng by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  rw [WP.block_append_iff]
  refine WP.mono (copyW_ok hs₂ (dst := P.sF) (src := nf) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain rNG : wordsVal s₃.mem base ng P.L = wordsVal s₂.mem base ng P.L := O₃.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  refine WP.mono (copyW_ok hs₃ (dst := P.sG) (src := ng) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun t' ⟨e₄, k₄, O₄⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [O₄.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]), e₃, rNF]; exact e₁
  · rw [e₄, rNG]; exact e₂
  · exact (k₁.trans k₂).trans ((k₃.trans k₄).mono (by decide))
  · refine ((U₁.trans U₂).trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- A batch's update of `f`, `g`, by the matrix in `x4`–`x7`, staged in `[nf]`, `[ng]`
through `[t]`, past `g` in the table, the combinations called. -/
theorem fgUpdP_ok {P : InvCfg} {nf ng t : Nat} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hnf : P.sG + 8 * P.L ≤ nf) (hng : nf + 8 * P.L ≤ ng) (htt : ng + 8 * P.L ≤ t)
    (hte : t + 8 * P.L ≤ P.tbl + 9 * (8 * P.M.n)) (hnf8 : nf % 8 = 0) (hng8 : ng % 8 = 0) (ht8 : t % 8 = 0)
    (hp : p < 2 ^ (64 * P.M.n)) (h12 : s.gpr .x12 = 0) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (P.fgUpdateP nf ng t) s fun t' =>
      (wordsVal t'.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t'.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs linRegs s t' ∧
      Unch base [(t, 8 * P.L), (nf, 8 * P.L), (ng, 8 * P.L), (P.sF, 8 * P.L), (P.sG, 8 * P.L)] s.mem t'.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, -, -, -, -, -⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain hp' : p < 2 ^ (64 * (P.L - 1)) := by rw [eL, Nat.add_sub_cancel]; exact hp
  refine WP.seq (WP.mono (fHalfP_ok hs h12 false h4 h5 huv
    (T := t) (x := P.sF) (y := P.sG) (dst := nf) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    hF hG hf hg hp' hdf) fun s₁ ⟨e₁, k₁, U₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rF : wordsVal s₁.mem base P.sF P.L = wordsVal s.mem base P.sF P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sF + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sF + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  obtain rG : wordsVal s₁.mem base P.sG P.L = wordsVal s.mem base P.sG P.L :=
    Unch.wv2 U₁ (Or.inl (show P.sG + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show P.sG + 8 * P.L ≤ nf by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  refine WP.seq (WP.mono (fHalfP_ok hs₁ (by rw [k₁.gpr _ (by decide), h12]) true
    (by rw [show rowW true = .x6 from rfl, k₁.gpr _ (by decide)]; exact h6) (by rw [show rowW' true = .x7 from rfl, k₁.gpr _ (by decide)]; exact h7) hqr
    (T := t) (x := P.sF) (y := P.sG) (dst := ng) (L := P.L) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by rw [rF]; exact hF) (by rw [rG]; exact hG) hf hg hp' hdg) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base nf P.L = wordsVal s₁.mem base nf P.L :=
    Unch.wv2 U₂ (Or.inl (show nf + 8 * P.L ≤ t by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) (Or.inl (show nf + 8 * P.L ≤ ng by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]))
      (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  rw [WP.block_append_iff]
  refine WP.mono (copyW_ok hs₂ (dst := P.sF) (src := nf) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun s₃ ⟨e₃, k₃, O₃⟩ => ?_
  obtain hs₃ := hs₂.of_keepRegs k₃ (by decide)
  obtain rNG : wordsVal s₃.mem base ng P.L = wordsVal s₂.mem base ng P.L := O₃.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
  refine WP.mono (copyW_ok hs₃ (dst := P.sG) (src := ng) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) P.L (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])
    (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn])) fun t' ⟨e₄, k₄, O₄⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [O₄.wordsVal (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]) (by omega_using [hnf, hng, htt, hte, hnf8, hng8, ht8, eL, eF, eG, n4, htbl, htbl8, hn]), e₃, rNF]; exact e₁
  · rw [e₄, rNG]; exact e₂
  · exact (k₁.trans k₂).trans ((k₃.trans k₄).mono (by decide))
  · refine ((U₁.trans U₂).trans (O₃.unch.trans O₄.unch)).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- A batch's update of `f`, `g`, by the matrix in `x4`–`x7`. -/
theorem fgUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hp : p < 2 ^ (64 * P.M.n)) (h12 : s.gpr .x12 = 0) {u v q r f g : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hF : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = f % ((2 ^ (64 * P.L) : Nat) : Int))
    (hG : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = g % ((2 ^ (64 * P.L) : Nat) : Int))
    (hf : |f| ≤ p) (hg : |g| ≤ p) (hdf : 2 ^ 59 ∣ u * f + v * g) (hdg : 2 ^ 59 ∣ q * f + r * g) :
    WP isa (.block (fgCode P)) s fun t =>
      (wordsVal t.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((u * f + v * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        ((q * f + r * g) / 2 ^ 59) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
      Unch base [(P.sT, 8 * P.L), (P.sNF, 8 * P.L), (P.sNG, 8 * P.L), (P.sF, 8 * P.L), (P.sG, 8 * P.L)] s.mem t.mem := by
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl8 := hL.tbl8
  exact fgUpdAt_ok hL hs (by omega_using [eL, eG, eNF]) (by omega_using [eL, eNF, eNG])
    (by omega_using [eL, eNG, eT]) (by omega_using [eL, eT, n4]) (by omega_using [eNF, htbl8])
    (by omega_using [eNG, htbl8]) (by omega_using [eT, htbl8]) hp h12 h4 h5 h6 h7 huv hqr hF hG hf hg hdf hdg

/-- A batch's update of `a`, `b`, by the matrix in `x4`–`x7`. -/
theorem abUpd_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) (h12 : s.gpr .x12 = 0) {u v q r a b : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hA : (wordsVal s.mem base P.sA P.M.n : Int) = a) (hB : (wordsVal s.mem base P.sB P.M.n : Int) = b)
    (ha : |a| ≤ p) (hb : |b| ≤ p) :
    WP isa (.block (abCode P)) s fun t =>
      (wordsVal t.mem base P.sA P.M.n : Int) = Divstep.mred p P.M.minv.toNat (u * a + v * b) ∧
      (wordsVal t.mem base P.sB P.M.n : Int) = Divstep.mred p P.M.minv.toNat (q * a + r * b) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s t ∧
      Unch base [(P.sT, 8 * (P.M.n + 2)), (P.sNF, 8 * P.M.n), (P.sB, 8 * P.M.n), (P.sA, 8 * P.M.n)] s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl; have hmo := hM.mo
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs hM hL.mo8 h12 (w := .x4) (w' := .x5) (by decide) (by decide) h4 h5 huv
    (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sNF) (by omega_using [eA, n4, htbl]) (by omega_using [eA, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eT, n4, htbl])
    (by omega_using [eT, htbl8]) (by omega_using [eNF, n4, htbl]) (by omega_using [eNF, htbl8]) (by omega_using [eA, eT]) (by omega_using [eB, eT]) (by omega_using [eNF, eT]) (by omega_using [eT, n4, hmt]) hA hB ha hb)
    fun s₁ ⟨e₁, k₁, U₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rA : wordsVal s₁.mem base P.sA P.M.n = wordsVal s.mem base P.sA P.M.n :=
    Unch.wv2 U₁ (Or.inl (show P.sA + 8 * P.M.n ≤ P.sT by omega_using [eA, eT]))
      (Or.inl (show P.sA + 8 * P.M.n ≤ P.sNF by omega_using [eA, eNF])) (by omega_using [eA, n4, htbl, hn])
  obtain rB : wordsVal s₁.mem base P.sB P.M.n = wordsVal s.mem base P.sB P.M.n :=
    Unch.wv2 U₁ (Or.inl (show P.sB + 8 * P.M.n ≤ P.sT by omega_using [eB, eT]))
      (Or.inl (show P.sB + 8 * P.M.n ≤ P.sNF by omega_using [eB, eNF])) (by omega_using [eB, n4, htbl, hn])
  obtain M₁ : ModOkA P.M size p s₁.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [Unch.wv2 U₁ (by dsimp only; omega_using [eT, n4, hmt]) (by dsimp only; omega_using [eNF, hmt]) (by omega_using [hn, hmo])]; exact hM.val, hM.inv, hM.red, hM.call⟩
  rw [WP.block_append_iff]
  refine WP.mono (abHalf_ok hs₁ M₁ hL.mo8 (by rw [k₁.gpr _ (by decide), h12]) (w := .x6) (w' := .x7) (by decide)
    (by decide) (by rw [k₁.gpr _ (by decide)]; exact h6) (by rw [k₁.gpr _ (by decide)]; exact h7) hqr
    (T := P.sT) (x := P.sA) (y := P.sB) (dst := P.sB) (by omega_using [eA, n4, htbl]) (by omega_using [eA, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eT, n4, htbl])
    (by omega_using [eT, htbl8]) (by omega_using [eB, n4, htbl]) (by omega_using [eB, htbl8]) (by omega_using [eA, eT]) (by omega_using [eB, eT]) (by omega_using [eB, eT]) (by omega_using [eT, n4, hmt])
    (by rw [rA]; exact hA) (by rw [rB]; exact hB) ha hb) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base P.sNF P.M.n = wordsVal s₁.mem base P.sNF P.M.n :=
    Unch.wv2 U₂ (Or.inl (show P.sNF + 8 * P.M.n ≤ P.sT by omega_using [eNF, eT]))
      (Or.inr (show P.sB + 8 * P.M.n ≤ P.sNF by omega_using [eB, eNF])) (by omega_using [eNF, n4, htbl, hn])
  refine WP.mono (copyW_ok hs₂ (dst := P.sA) (src := P.sNF) (by omega_using [eNF, htbl8]) (by omega_using [eA, htbl8]) P.M.n (by omega_using [eNF, n4, htbl]) (by omega_using [eA, n4, htbl])
    (by omega_using [eA, eNF])) fun t ⟨e₃, k₃, O₃⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [e₃, rNF]; exact e₁
  · rw [O₃.wordsVal (by omega_using [eA, eB]) (by omega_using [eB, n4, htbl, hn])]; exact e₂
  · exact (k₁.trans k₂).trans (k₃.mono (by decide))
  · refine ((U₁.trans U₂).trans O₃.unch).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h <;> simp only [h, true_or, or_true]

/-- A batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` by their matrix. -/
theorem batch_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) {I : Divstep.IState} (hI : IInv P base I s)
    (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ p) (hb : |I.b| ≤ p) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) :
    WP isa P.batch s fun t =>
      IInv P base (Divstep.batch 59 p P.M.minv.toNat I) t ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x16, .x17, .x19] s t ∧
      Unch base (batchW P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, eB, eNF, eNG, eT⟩ := slots P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 59
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 59
  rw [InvCfg.batch]
  refine WP.seq (WP.mono (words_ok pwords_divOk hL hs hI hd hf1 hj hj' h19) fun s₁ h₁ => WP.seq (WP.mono h₁ fun s₂ h₂ => ?_))
  obtain ⟨hD, hU, hV, hQ, hR, c19, m₂, k₂⟩ := h₂
  obtain hs₂ := hs.of_keepRegs k₂ (by decide)
  rw [update_eq, WP.block_append_iff]
  refine WP.mono (movzI_ok s₂ .x12 0) fun s₃ ⟨c12, k₃⟩ => ?_
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain z₃ : s₃.gpr .x12 = 0 := by rw [c12]; rfl
  obtain m₃ : s₃.mem = s.mem := by rw [k₃.mem, m₂]
  rw [WP.block_append_iff]
  refine WP.mono (fgUpd_ok hL hs₃ (hM.val ▸ wordsVal_lt _ _ _ _ : p < 2 ^ (64 * P.M.n)) z₃ (u := _) (v := _) (q := _) (r := _)
    (by rw [k₃.gpr _ (by decide)]; exact hU) (by rw [k₃.gpr _ (by decide)]; exact hV)
    (by rw [k₃.gpr _ (by decide)]; exact hQ) (by rw [k₃.gpr _ (by decide)]; exact hR) buv bqr
    (by rw [m₃]; exact hI.f) (by rw [m₃]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₄ ⟨eF₄, eG₄, k₄, U₄⟩ => ?_
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  have g₄ : ∀ r ∉ [Reg.x2, .x3, .x8, .x9, .x10, .x16, .x17], s₄.gpr r = s₃.gpr r := k₄.gpr
  obtain rd₄ : ∀ {d k : Nat}, d + 8 * k ≤ P.sNF → P.sG + 8 * P.L ≤ d → d + 8 * k ≤ size →
      wordsVal s₄.mem base d k = wordsVal s₃.mem base d k := fun h1 h2 h3 =>
    U₄.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        omega_using [eNF, eT, h1, eNG, eF, eG, h2]) (by omega_using [h3, hn])
  obtain M₄ : ModOkA P.M size p s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by
      rw [U₄.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hmt := hL.mo_tbl
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
          omega_using [eL, eT, hmt, n4, eNF, eNG, eF, eG]) (by have := hM.mo; omega_using [this, hn]), m₃]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  refine WP.mono (abUpd_ok hL hs₄ M₄ (by rw [g₄ _ (by decide), z₃]) (u := _) (v := _) (q := _) (r := _)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hU) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hV)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hQ) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hR)
    buv bqr (by rw [rd₄ (by omega_using [eA, eNF]) (by omega_using [eL, eG, eA]) (by omega_using [eA, n4, htbl]), m₃]; exact hI.a)
    (by rw [rd₄ (by omega_using [eB, eNF]) (by omega_using [eL, eG, eB]) (by omega_using [eB, n4, htbl]), m₃]; exact hI.b) ha hb) fun t ⟨eA₅, eB₅, k₅, U₅⟩ => ?_
  obtain rd₅ : ∀ {d k : Nat}, d + 8 * k ≤ P.sA → d + 8 * k ≤ size →
      wordsVal t.mem base d k = wordsVal s₄.mem base d k := fun h1 h3 =>
    U₅.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;>
        omega_using [eA, eT, h1, eNF, eB]) (by omega_using [h3, hn])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Divstep.batch]
    rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hD
  · simp only [Divstep.batch]
    rw [rd₅ (by omega_using [eL, eF, eA]) (by omega_using [eL, eF, n4, htbl])]; exact eF₄
  · simp only [Divstep.batch]
    rw [rd₅ (by omega_using [eL, eG, eA]) (by omega_using [eL, eG, n4, htbl])]; exact eG₄
  · simp only [Divstep.batch]; exact eA₅
  · simp only [Divstep.batch]; exact eB₅
  · rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact c19
  · refine (((k₂.mono ?_).trans ((Keeps.regs k₃).mono ?_)).trans (k₄.mono ?_)).trans (k₅.mono ?_) <;> decide
  · have U := U₄.trans U₅
    rw [m₃] at U
    refine (U.outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
      omega_using [eL, eT, eNF, eNG, eF, eG, eB, eA]

/-! ## Signed coefficients -/

/-- `[t + 8]` (`n + 1` words) holding `r ∈ (-p, 2p)` becomes `norm p r`, in `[0, p)`. -/
theorem normC_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0) {t : Nat}
    (ht : t + 8 * (M.n + 2) ≤ size) (ht8 : t % 8 = 0) (htm : t + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ t)
    {r : Int} (hr0 : -(p : Int) < r) (hr1 : r < 2 * p)
    (hR : (wordsVal s.mem base (t + 8) (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      r % ((2 ^ (64 * (M.n + 1)) : Nat) : Int)) :
    WP isa (.block (normC M t)) s fun u =>
      (wordsVal u.mem base (t + 8) (M.n + 1) : Int) = Divstep.norm p r ∧
      KeepRegs [.x2, .x3, .x9] s u ∧ Outside base (t + 8) (8 * (M.n + 1)) s.mem u.mem := by
  have hn := hs.nowrap
  have hP : wordsVal s.mem base M.mo M.n = p := hM.val
  have hmo := hM.mo
  simp only [normC, List.append_assoc]
  -- `r`'s sign.
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs (d := t + 8 * (M.n + 1)) (by omega_arith) (by omega_arith) .x3) fun s₃ ⟨l₃, k₃, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sgnMask_ok s₃ (by rw [k₃.gpr _ (by decide), h12])) fun s₄ ⟨g₄, mk₄, k₄, _⟩ => ?_
  obtain hs₄ := (hs.of_keeps k₃ (by decide)).of_keeps k₄ (by decide)
  obtain z₄ : s₄.gpr .x12 = 0 := by rw [k₄.gpr _ (by decide), k₃.gpr _ (by decide), h12]
  obtain m₄ : s₄.mem = s.mem := by rw [k₄.mem, k₃.mem]
  -- `R₁ = R + (p if negative)`.
  rw [WP.block_append_iff]
  refine WP.mono (chainAdd_ok hs₄ (m := some .x9) ⟨by decide, mk₄⟩ z₄ (d := t + 8) (mo := M.mo) (n := M.n) hmo
    hmo8 (by omega_arith) (by omega_arith) (by omega_arith)) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  obtain hs₅ := hs₄.of_keepRegs k₅ (by decide)
  obtain z₅ : s₅.gpr .x12 = 0 := by rw [k₅.gpr _ (by decide), z₄]
  obtain P₅ : wordsVal s₅.mem base M.mo M.n = p := by rw [O₅.wordsVal (by omega_arith) (by omega_arith), m₄, hP]
  -- `R₂ = R₁ - p`.
  rw [WP.block_append_iff]
  refine WP.mono (chainSub_ok hs₅ z₅ (d := t + 8) (mo := M.mo) (n := M.n) hmo hmo8 (by omega_arith) (by omega_arith)
    (by omega_arith)) fun s₆ ⟨e₆, k₆, O₆⟩ => ?_
  obtain hs₆ := hs₅.of_keepRegs k₆ (by decide)
  obtain z₆ : s₆.gpr .x12 = 0 := by rw [k₆.gpr _ (by decide), z₅]
  obtain P₆ : wordsVal s₆.mem base M.mo M.n = p := by rw [O₆.wordsVal (by omega_arith) (by omega_arith), P₅]
  -- `R₂`'s sign.
  rw [WP.block_append_iff]
  refine WP.mono (ld_ok hs₆ (d := t + 8 * (M.n + 1)) (by omega_arith) (by omega_arith) .x3) fun s₇ ⟨l₇, k₇, _⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sgnMask_ok s₇ (by rw [k₇.gpr _ (by decide), z₆])) fun s₈ ⟨g₈, mk₈, k₈, _⟩ => ?_
  obtain hs₈ := (hs₆.of_keeps k₇ (by decide)).of_keeps k₈ (by decide)
  obtain z₈ : s₈.gpr .x12 = 0 := by rw [k₈.gpr _ (by decide), k₇.gpr _ (by decide), z₆]
  obtain m₈ : s₈.mem = s₆.mem := by rw [k₈.mem, k₇.mem]
  -- `R₃ = R₂ + (p if negative)`.
  refine WP.mono (chainAdd_ok hs₈ (m := some .x9) ⟨by decide, mk₈⟩ z₈ (d := t + 8) (mo := M.mo) (n := M.n) hmo
    hmo8 (by omega_arith) (by omega_arith) (by omega_arith)) fun u ⟨e₉, k₉, O₉⟩ => ?_
  refine ⟨?_, ((((((Keeps.regs k₃).mono (by decide)).trans ((Keeps.regs k₄).mono (by decide))).trans
    (k₅.mono (by decide))).trans (k₆.mono (by decide))).trans ((Keeps.regs k₇).mono (by decide))).trans
    (((Keeps.regs k₈).mono (by decide)).trans (k₉.mono (by decide))), fun x hx => ?_⟩
  rotate_left
  · rw [O₉ x hx, m₈, O₆ x hx, O₅ x hx, m₄]
  -- The arithmetic.
  obtain hpA : p < 2 ^ (64 * M.n) := hP ▸ wordsVal_lt _ _ _ _
  obtain hQ : 2 ^ (64 * (M.n + 1)) = 2 ^ (64 * M.n) * 2 ^ 64 := by rw [pow64_succ, Nat.mul_comm]
  obtain l₃' : s₃.gpr .x3 = word s.mem base (t + 8 + 8 * M.n) := by
    rw [l₃, show t + 8 * (M.n + 1) = t + 8 + 8 * M.n by omega_arith]
  obtain l₇' : s₇.gpr .x3 = word s₆.mem base (t + 8 + 8 * M.n) := by
    rw [l₇, show t + 8 * (M.n + 1) = t + 8 + 8 * M.n by omega_arith]
  exact Divstep.norm_nat (A := 2 ^ (64 * M.n)) (B := 2 ^ 64) (H := 2 ^ 63) (p := p) (r := r)
    (R := wordsVal s.mem base (t + 8) (M.n + 1)) (R₁ := wordsVal s₅.mem base (t + 8) (M.n + 1))
    (R₂ := wordsVal s₆.mem base (t + 8) (M.n + 1)) (R₃ := wordsVal u.mem base (t + 8) (M.n + 1))
    rfl rfl (Nat.two_pow_pos _) hpA hr0 hr1 (hQ ▸ wordsVal_lt _ _ _ _) (by rw [← hQ]; exact hR)
    (by rw [e₅]; simp only [mk]; rw [masked_top (by rw [g₄, l₃']), m₄, hP, hQ])
    (hQ ▸ wordsVal_lt _ _ _ _) (by rw [P₅, hQ] at e₆; exact e₆)
    (by rw [e₉]; simp only [mk]; rw [masked_top (by rw [g₈, l₇']), m₈, P₆, hQ])

/-- `[dst] ≡ mredRaw p m T` (`n + 1` words, signed), for `[t]` (`n + 1` words)
holding `T`, `|T| ≤ 2^63 p`. -/
theorem mredS_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0) {dst t : Nat}
    (ht : t + 8 * (M.n + 2) ≤ size) (ht8 : t % 8 = 0) (hd : dst + 8 * (M.n + 1) ≤ size) (hd8 : dst % 8 = 0)
    (htm : t + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ t)
    (hdt : dst + 8 * (M.n + 1) ≤ t ∨ t + 8 * (M.n + 2) ≤ dst) {md : Option Nat}
    (hmd : MdOk M md size s.mem base) {T : Int} (hT : |T| ≤ 2 ^ 63 * p)
    (hW : (wordsVal s.mem base t (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      T % ((2 ^ (64 * (M.n + 1)) : Nat) : Int)) :
    WP isa (.block (mredS M dst t md)) s fun u =>
      (wordsVal u.mem base dst (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
        Divstep.mredRaw p M.minv.toNat T % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) ∧
      KeepRegs [.x2, .x3, .x8, .x9, .x10, .x16, .x17] s u ∧
      ∃ m₁, Outside base t (8 * (M.n + 2)) s.mem m₁ ∧ Outside base dst (8 * (M.n + 1)) m₁ u.mem := by
  have hn := hs.nowrap
  have hP : wordsVal s.mem base M.mo M.n = p := hM.val
  have hmo := hM.mo
  simp only [mredS, List.append_assoc]
  -- `x16 = k`, `[t]` sign-extended.
  rw [WP.block_append_iff]
  refine WP.mono (mredHead_ok hs h12 ht ht8 hmd) fun s₁ ⟨x₁, e₁, k₁, O₁⟩ => ?_
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain z₁ : s₁.gpr .x12 = 0 := by rw [k₁.gpr _ (by decide), h12]
  obtain P₁ : wordsVal s₁.mem base M.mo M.n = p := by rw [O₁.wordsVal (by omega_arith) (by omega_arith), hP]
  -- `[t] += k p`.
  rw [WP.block_append_iff]
  refine WP.mono (mulAdd_ok hs₁ (w := .x16) (by decide) z₁ (dst := t) (src := M.mo) (k := M.n) (K := M.n + 2)
    (by omega_arith) hmo hmo8 ht ht8 htm) fun s₂ ⟨e₂, k₂, O₂⟩ => ?_
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  -- `[dst] = R`.
  refine WP.mono (copyW_ok hs₂ (dst := dst) (src := t + 8) (by omega_arith) hd8 (M.n + 1) (by omega_arith) hd
    (by omega_arith)) fun u ⟨eu, ku, Ou⟩ => ?_
  refine ⟨?_, ((k₁.mono (by decide)).trans (k₂.mono (by decide))).trans (ku.mono (by decide)), s₂.mem,
    fun x hx => by rw [O₂ x hx, O₁ x (by omega_arith)], Ou⟩
  -- The arithmetic.
  obtain hp0 : 0 < p := by
    have := hM.inv
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.zero_mul] at this; exact absurd this (by decide)
    · exact h
  obtain hpA : p < 2 ^ (64 * M.n) := hP ▸ wordsVal_lt _ _ _ _
  obtain hQ : 2 ^ (64 * (M.n + 1)) = 2 ^ (64 * M.n) * 2 ^ 64 := by rw [pow64_succ, Nat.mul_comm]
  obtain hQ' : 2 ^ (64 * (M.n + 2)) = 2 ^ (64 * M.n) * 2 ^ 64 * 2 ^ 64 := by
    rw [show M.n + 2 = M.n + 1 + 1 from rfl, pow64_succ, hQ, Nat.mul_comm]
  obtain eR : wordsVal s₂.mem base t (M.n + 2) % 2 ^ 64 + 2 ^ 64 * wordsVal s₂.mem base (t + 8) (M.n + 1) =
      wordsVal s₂.mem base t (M.n + 2) := by
    rw [show M.n + 2 = M.n + 1 + 1 from rfl, wordsVal, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (BitVec.isLt _)]
  obtain key := Divstep.mredRaw_nat (A := 2 ^ (64 * M.n)) (B := 2 ^ 64) (H := 2 ^ 63) (p := p) (m := M.minv.toNat)
    (t := T) (W := wordsVal s.mem base t (M.n + 1)) (k := (s₁.gpr .x16).toNat)
    (E := wordsVal s₂.mem base t (M.n + 2)) (R := wordsVal s₂.mem base (t + 8) (M.n + 1))
    rfl rfl (Nat.two_pow_pos _) hp0 hpA hM.inv hT (hQ ▸ wordsVal_lt _ _ _ _) (by rw [← hQ]; exact hW)
    (by rw [x₁, wordsVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (BitVec.isLt _)])
    (by rw [e₂, e₁, P₁, sgnW_top, hQ', hQ])
    (by have := eR; omega_arith)
  rw [eu, hQ]
  exact key

/-! ## A batch with signed coefficients -/

/-- The signed batches' slots, from the table area. -/
theorem slotsS (P : InvCfg) :
    P.sBS = P.tbl + 24 * (P.M.n + 1) ∧ P.sNFS = P.tbl + 32 * (P.M.n + 1) ∧
      P.sNGS = P.tbl + 40 * (P.M.n + 1) ∧ P.sTS = P.tbl + 48 * (P.M.n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [InvCfg.sTS, InvCfg.sNGS, InvCfg.sNFS, InvCfg.sBS, InvCfg.sA, InvCfg.L] <;> omega_using []

/-- What a signed batch writes: the slots, `7 n + 8` words. -/
def batchWS (P : InvCfg) : List (Nat × Nat) := [(P.tbl, 8 * (7 * P.M.n + 8))]

/-- The signed batch state in memory: `d` in `x1`, `f`, `g`, `a`, `b` (two's
complement, `n + 1` words). -/
structure IInvS (P : InvCfg) (base : Addr) (I : Divstep.IState) (s : State) : Prop where
  d : s.gpr .x1 = BitVec.ofInt 64 I.d
  f : (wordsVal s.mem base P.sF P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.f % ((2 ^ (64 * P.L) : Nat) : Int)
  g : (wordsVal s.mem base P.sG P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.g % ((2 ^ (64 * P.L) : Nat) : Int)
  a : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.a % ((2 ^ (64 * P.L) : Nat) : Int)
  b : (wordsVal s.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = I.b % ((2 ^ (64 * P.L) : Nat) : Int)

/-- The batch state as `IInv` has it, for the low words of `f`, `g`. -/
theorem IInvS.toIInv {P : InvCfg} {base : Addr} {I : Divstep.IState} {s : State} (h : IInvS P base I s) :
    IInv P base ⟨I.d, I.f, I.g, wordsVal s.mem base P.sA P.M.n, wordsVal s.mem base P.sB P.M.n⟩ s :=
  ⟨h.d, h.f, h.g, rfl, rfl⟩

/-- Half a batch's update of `a`, `b`: `[dst] ≡ mredRaw (u a + v b)` (`n + 1` words, signed). -/
theorem abHalfS_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {p : Nat}
    (hM : ModOkA M size p s.mem base) (hmo8 : M.mo % 8 = 0) (h12 : s.gpr .x12 = 0)
    (sw : Bool)
    {u v : Int} (hu : s.gpr (rowW sw) = BitVec.ofInt 64 u) (hv : s.gpr (rowW' sw) = BitVec.ofInt 64 v) (huv : |u| + |v| ≤ 2 ^ 59)
    {T x y dst : Nat} (hx : x + 8 * (M.n + 1) ≤ size) (hy : y + 8 * (M.n + 1) ≤ size) (hT : T + 8 * (M.n + 2) ≤ size) (hT8 : T % 8 = 0) (hd : dst + 8 * (M.n + 1) ≤ size)
    (hd8 : dst % 8 = 0) (hTx : T + 8 * (M.n + 2) ≤ x ∨ x + 8 * (M.n + 1) ≤ T)
    (hTy : T + 8 * (M.n + 2) ≤ y ∨ y + 8 * (M.n + 1) ≤ T)
    (hdT : dst + 8 * (M.n + 1) ≤ T ∨ T + 8 * (M.n + 2) ≤ dst) (hTm : T + 8 * (M.n + 2) ≤ M.mo ∨ M.mo + 8 * M.n ≤ T)
    {md : Option Nat} (hmd : MdOk M md size s.mem base)
    (hmdT : ∀ d, md = some d → T + 8 * (M.n + 2) ≤ d ∨ d + 8 ≤ T) {a b : Int}
    (ha : (wordsVal s.mem base x (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      a % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (hb : (wordsVal s.mem base y (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
      b % ((2 ^ (64 * (M.n + 1)) : Nat) : Int))
    (ha0 : |a| ≤ 2 * p) (hb0 : |b| ≤ 2 * p) :
    WP isa (.seq (linP sw T x y (M.n + 1)) (.block (mredS M dst T md))) s
      fun t =>
        (wordsVal t.mem base dst (M.n + 1) : Int) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) =
          Divstep.mredRaw p M.minv.toNat (u * a + v * b) % ((2 ^ (64 * (M.n + 1)) : Nat) : Int) ∧
        KeepRegs linRegs s t ∧
        Unch base [(T, 8 * (M.n + 2)), (dst, 8 * (M.n + 1))] s.mem t.mem := by
  have hn := hs.nowrap
  have hn0 := hM.n0
  refine WP.seq (WP.mono (linP_ok hs h12 sw (by
      rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
        Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv)]
      exact huv) (by omega_using [])
    hx hy (by omega_using [hT]) (by omega_using [hTx]) (by omega_using [hTy])) fun s₁ ⟨e₁, k₁, O₁⟩ => ?_)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  rw [hu, hv, Divstep.toInt_small (le_trans (le_add_of_nonneg_right (abs_nonneg _)) huv),
    Divstep.toInt_small (le_trans (le_add_of_nonneg_left (abs_nonneg _)) huv), Divstep.cong_comb ha hb] at e₁
  obtain hM₁ := modOk_out hM O₁ (by omega_using [hTm]) hn
  obtain hp0 : (0 : Int) < p := by
    have := hM.inv
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.zero_mul] at this; exact absurd this (by decide)
    · exact_mod_cast h
  obtain hT' : |u * a + v * b| ≤ 2 ^ 63 * (p : Int) := Divstep.comb_le2 (N := 59) (by decide) hp0 huv ha0 hb0
  refine WP.mono (mredS_ok hs₁ hM₁ hmo8 (by rw [k₁.gpr _ (by decide), h12]) hT hT8 hd hd8 hTm hdT
    (hmd.congr fun d e => O₁.word (by have := hmdT d e; omega_arith) (by have := (hmd d e).1; omega_arith)) hT' e₁)
    fun t ⟨e, k, m₁, Ot, Od⟩ => ⟨e, k₁.trans (k.mono (by decide)), ?_⟩
  exact ((O₁.mono (n' := 8 * (M.n + 2)) (Nat.le_refl _) (by omega_using [])).unch.trans (Ot.unch.trans Od.unch)).mono
    fun w hw => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h <;> simp [h]

/-- A seeded inversion's word `-m⁻¹ mod 2^64` is apart from its working slots. -/
def MdApart (P : InvCfg) : Prop := ∀ d, P.md = some d → d + 8 ≤ P.tbl ∨ P.tbl + 9 * (8 * P.M.n) ≤ d

/-- A signed batch's update of `a`, `b`, by the matrix in `x4`–`x7`. -/
theorem abUpdS_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) (h12 : s.gpr .x12 = 0) {u v q r a b : Int}
    (h4 : s.gpr .x4 = BitVec.ofInt 64 u) (h5 : s.gpr .x5 = BitVec.ofInt 64 v)
    (h6 : s.gpr .x6 = BitVec.ofInt 64 q) (h7 : s.gpr .x7 = BitVec.ofInt 64 r)
    (huv : |u| + |v| ≤ 2 ^ 59) (hqr : |q| + |r| ≤ 2 ^ 59)
    (hA : (wordsVal s.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = a % ((2 ^ (64 * P.L) : Nat) : Int))
    (hB : (wordsVal s.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) = b % ((2 ^ (64 * P.L) : Nat) : Int))
    (ha : |a| ≤ 2 * p) (hb : |b| ≤ 2 * p) (hmd : MdOk P.M P.md size s.mem base) (hda : MdApart P) :
    WP isa P.abUpdateS s fun t =>
      (wordsVal t.mem base P.sA P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (u * a + v * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      (wordsVal t.mem base P.sBS P.L : Int) % ((2 ^ (64 * P.L) : Nat) : Int) =
        Divstep.mredRaw p P.M.minv.toNat (q * a + r * b) % ((2 ^ (64 * P.L) : Nat) : Int) ∧
      KeepRegs linRegs s t ∧
      Unch base [(P.sTS, 8 * (P.M.n + 2)), (P.sNFS, 8 * P.L), (P.sBS, 8 * P.L), (P.sA, 8 * P.L)] s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, -, -, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, eNF, -, eT⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8; have hmt := hL.mo_tbl; have hmo := hM.mo
  rw [eL] at hA hB ⊢
  rw [InvCfg.abUpdateS, eL]
  refine WP.seq (WP.mono (abHalfS_ok hs hM hL.mo8 h12 false h4 h5 huv
    (T := P.sTS) (x := P.sA) (y := P.sBS) (dst := P.sNFS) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) hmd (fun d e => by have := hda d e; omega_arith) hA hB ha hb)
    fun s₁ ⟨e₁, k₁, U₁⟩ => ?_)
  have hmd₁ : MdOk P.M P.md size s₁.mem base := hmd.congr fun d e => U₁.word (fun w hw => by
    have := hda d e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) (by have := (hmd d e).1; omega_arith)
  obtain hs₁ := hs.of_keepRegs k₁ (by decide)
  obtain rA : wordsVal s₁.mem base P.sA (P.M.n + 1) = wordsVal s.mem base P.sA (P.M.n + 1) :=
    Unch.wv2 U₁ (by dsimp only; omega_arith) (by dsimp only; omega_arith) (by omega_arith)
  obtain rB : wordsVal s₁.mem base P.sBS (P.M.n + 1) = wordsVal s.mem base P.sBS (P.M.n + 1) :=
    Unch.wv2 U₁ (by dsimp only; omega_arith) (by dsimp only; omega_arith) (by omega_arith)
  obtain M₁ : ModOkA P.M size p s₁.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by rw [Unch.wv2 U₁ (by dsimp only; omega_arith) (by dsimp only; omega_arith) (by omega_arith)]; exact hM.val,
    hM.inv, hM.red, hM.call⟩
  refine WP.seq (WP.mono (abHalfS_ok hs₁ M₁ hL.mo8 (by rw [k₁.gpr _ (by decide), h12]) true
    (by rw [show rowW true = .x6 from rfl, k₁.gpr _ (by decide)]; exact h6)
    (by rw [show rowW' true = .x7 from rfl, k₁.gpr _ (by decide)]; exact h7) hqr
    (T := P.sTS) (x := P.sA) (y := P.sBS) (dst := P.sBS) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) hmd₁ (fun d e => by have := hda d e; omega_arith)
    (by rw [rA]; exact hA) (by rw [rB]; exact hB) ha hb) fun s₂ ⟨e₂, k₂, U₂⟩ => ?_)
  obtain hs₂ := hs₁.of_keepRegs k₂ (by decide)
  obtain rNF : wordsVal s₂.mem base P.sNFS (P.M.n + 1) = wordsVal s₁.mem base P.sNFS (P.M.n + 1) :=
    Unch.wv2 U₂ (by dsimp only; omega_arith) (by dsimp only; omega_arith) (by omega_arith)
  refine WP.mono (copyW_ok hs₂ (dst := P.sA) (src := P.sNFS) (by omega_arith) (by omega_arith) (P.M.n + 1)
    (by omega_arith) (by omega_arith) (by omega_arith)) fun t ⟨e₃, k₃, O₃⟩ => ⟨?_, ?_, ?_, ?_⟩
  · rw [e₃, rNF]; exact e₁
  · rw [O₃.wordsVal (by omega_arith) (by omega_arith)]; exact e₂
  · exact (k₁.trans k₂).trans (k₃.mono (by decide))
  · rw [← eL]
    refine ((U₁.trans U₂).trans O₃.unch).mono fun w hw => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with h | h | h | h | h <;> simp only [h, eL, true_or, or_true]

/-- A signed batch: `59` divsteps on the low words, then `f`, `g`, `a`, `b` by their matrix. -/
theorem batchS_ok {P : InvCfg} {base : Addr} {size p : Nat} (hL : InvLay P size) {s : State} (hs : Scr s base size)
    (hM : ModOkA P.M size p s.mem base) {I : Divstep.IState} (hI : IInvS P base I s)
    (hd : |I.d| ≤ 2 ^ 30) (hf1 : I.f % 2 = 1) (hf : |I.f| ≤ p) (hg : |I.g| ≤ p)
    (ha : |I.a| ≤ 2 * p) (hb : |I.b| ≤ 2 * p) {j : Nat} (hj : 1 ≤ j) (hj' : j < 2 ^ 64)
    (h19 : s.gpr .x19 = BitVec.ofNat 64 j) (hmd : MdOk P.M P.md size s.mem base) (hda : MdApart P) :
    WP isa P.batchS s fun t =>
      IInvS P base (Divstep.batchS 59 p P.M.minv.toNat I) t ∧ t.gpr .x19 = BitVec.ofNat 64 (j - 1) ∧
      KeepRegs [.x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19] s t ∧
      Unch base (batchWS P) s.mem t.mem := by
  have hn := hs.nowrap
  obtain ⟨eL, eF, eG, eA, -, -, -, -⟩ := slots P
  obtain ⟨eB, eNF, eNG, eT⟩ := slotsS P
  obtain n4 := hL.n4; have htbl := hL.tbl; have htbl8 := hL.tbl8
  obtain ⟨buv, bqr⟩ := Divstep.msteps_bnd I.d I.f I.g 59
  obtain ⟨mf, mg⟩ := Divstep.msteps_mat (d := I.d) (g := I.g) hf1 59
  rw [InvCfg.batchS]
  refine WP.seq (WP.mono (words_ok divsteps_divOk hL hs hI.toIInv hd hf1 hj hj' h19) fun s₁ h₁ => WP.seq (WP.mono h₁ fun s₂ h₂ => ?_))
  obtain ⟨hD, hU, hV, hQ, hR, c19, m₂, k₂⟩ := h₂
  obtain hs₂ := hs.of_keepRegs k₂ (by decide)
  refine WP.seq (WP.mono (movzI_ok s₂ .x12 0) fun s₃ ⟨c12, k₃⟩ => ?_)
  obtain hs₃ := hs₂.of_keeps k₃ (by decide)
  obtain z₃ : s₃.gpr .x12 = 0 := by rw [c12]; rfl
  obtain m₃ : s₃.mem = s.mem := by rw [k₃.mem, m₂]
  refine WP.seq (WP.mono (fgUpdP_ok hL hs₃ (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)
    (by omega_arith) (by omega_arith) (by omega_arith) (hM.val ▸ wordsVal_lt _ _ _ _ : p < 2 ^ (64 * P.M.n)) z₃ (u := _) (v := _) (q := _) (r := _)
    (by rw [k₃.gpr _ (by decide)]; exact hU) (by rw [k₃.gpr _ (by decide)]; exact hV)
    (by rw [k₃.gpr _ (by decide)]; exact hQ) (by rw [k₃.gpr _ (by decide)]; exact hR) buv bqr
    (by rw [m₃]; exact hI.f) (by rw [m₃]; exact hI.g) hf hg ⟨_, mf.symm⟩ ⟨_, mg.symm⟩)
    fun s₄ ⟨eF₄, eG₄, k₄, U₄⟩ => ?_)
  obtain hs₄ := hs₃.of_keepRegs k₄ (by decide)
  have g₄ : ∀ r ∉ linRegs, s₄.gpr r = s₃.gpr r := k₄.gpr
  obtain rd₄ : ∀ {d k : Nat}, d + 8 * k ≤ P.sNFS → P.sG + 8 * P.L ≤ d → d + 8 * k ≤ size →
      wordsVal s₄.mem base d k = wordsVal s₃.mem base d k := fun h1 h2 h3 =>
    U₄.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_using [h3, hn])
  obtain M₄ : ModOkA P.M size p s₄.mem base := ⟨hM.n0, hM.n10, hM.mo, hM.tmp, hM.sep,
    by
      rw [U₄.wordsVal (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hmt := hL.mo_tbl
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith)
        (by have := hM.mo; omega_using [this, hn]), m₃]
      exact hM.val, hM.inv, hM.red, hM.call⟩
  refine WP.mono (abUpdS_ok hL hs₄ M₄ (by rw [g₄ _ (by decide), z₃]) (u := _) (v := _) (q := _) (r := _)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hU) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hV)
    (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hQ) (by rw [g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hR)
    buv bqr (by rw [rd₄ (by omega_arith) (by omega_arith) (by omega_arith), m₃]; exact hI.a)
    (by rw [rd₄ (by omega_arith) (by omega_arith) (by omega_arith), m₃]; exact hI.b) ha hb
    (hmd.congr fun d e => by
      rw [U₄.word (fun w hw => by
        have := hda d e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith)
        (by have := (hmd d e).1; omega_arith), m₃]) hda)
    fun t ⟨eA₅, eB₅, k₅, U₅⟩ => ?_
  obtain rd₅ : ∀ {d k : Nat}, d + 8 * k ≤ P.sA → d + 8 * k ≤ size →
      wordsVal t.mem base d k = wordsVal s₄.mem base d k := fun h1 h3 =>
    U₅.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith) (by omega_using [h3, hn])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [Divstep.batchS]
    rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact hD
  · simp only [Divstep.batchS]
    rw [rd₅ (by omega_arith) (by omega_arith)]; exact eF₄
  · simp only [Divstep.batchS]
    rw [rd₅ (by omega_arith) (by omega_arith)]; exact eG₄
  · simp only [Divstep.batchS]; exact eA₅
  · simp only [Divstep.batchS]; exact eB₅
  · rw [k₅.gpr _ (by decide), g₄ _ (by decide), k₃.gpr _ (by decide)]; exact c19
  · refine (((k₂.mono ?_).trans ((Keeps.regs k₃).mono ?_)).trans (k₄.mono ?_)).trans (k₅.mono ?_) <;> decide
  · have U := U₄.trans U₅
    rw [m₃] at U
    refine (U.outside fun w hw => ?_).unch
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega_arith

end VG.Proof.Weierstrass.AArch64
