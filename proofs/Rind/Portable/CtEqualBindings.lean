module
public import Rind.Portable.Funs
public import Rind.Bytes
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result

/-! `ct_compare_16` on the portable backend, proven over its translation. -/

namespace rind.portable

/-- Base-256 digits of one length that read as the same number are the same. -/
theorem ofDigits_inj : ∀ {l1 l2 : List Nat}, l1.length = l2.length →
    (∀ d ∈ l1, d < 256) → (∀ d ∈ l2, d < 256) →
    Nat.ofDigits 256 l1 = Nat.ofDigits 256 l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | a :: xs, b :: ys, hl, h1, h2, h => by
    simp only [Nat.ofDigits_cons] at h
    have ha := h1 a (by simp)
    have hb := h2 b (by simp)
    have e : a = b := by omega
    subst e
    rw [ofDigits_inj (l1 := xs) (l2 := ys) (by simpa using hl) (fun d hd => h1 d (by simp [hd]))
      (fun d hd => h2 d (by simp [hd])) (by omega)]

/-- Bytes of one length that read as the same little-endian number are the
same. -/
theorem fromLEBytes_inj {a b : List U8} (hl : a.length = b.length)
    (h : (BitVec.fromLEBytes (a.map (·.bv))).toNat = (BitVec.fromLEBytes (b.map (·.bv))).toNat) :
    a = b := by
  rw [spec.toNat_fromLEBytes, spec.toNat_fromLEBytes, List.map_map, List.map_map] at h
  have := ofDigits_inj (by simpa using hl) (by simp; intro u _; scalar_tac)
    (by simp; intro u _; scalar_tac) h
  exact List.map_injective_iff.2 (fun x y hxy => by
    rw [U8.eq_equiv_bv_eq]; exact BitVec.eq_of_toNat_eq hxy) this

/-- A value of twice `n` bits is zero exactly when both its halves are. -/
theorem halves_eq_zero {n : Nat} (x : BitVec (2 * n)) :
    x.setWidth n = 0#n ∧ (x >>> n).setWidth n = 0#n ↔ x = 0#(2 * n) := by
  have hx := x.isLt
  simp only [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_zero,
    Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, Nat.pow_add]
  rw [hp] at hx
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx)] at h2
    rw [← Nat.div_add_mod x.toNat (2 ^ n), h1, h2]; simp
  · intro h; simp [h]

/-- `ct_compare_16`'s fold of 128 bits into 32 is zero exactly when they are. -/
theorem fold_eq_zero (d : BitVec 128) :
    ((d.setWidth 64 ||| (d >>> 64).setWidth 64).setWidth 32 |||
      ((d.setWidth 64 ||| (d >>> 64).setWidth 64) >>> 32).setWidth 32) = 0#32 ↔ d = 0#128 := by
  rw [BitVec.or_eq_zero_iff, halves_eq_zero (n := 32), BitVec.or_eq_zero_iff,
    halves_eq_zero (n := 64) d]

/-- `ct_compare_16` returns zero exactly when the blocks are equal. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.portable.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  unfold low.portable.cpu.ct_compare_16
  simp only [lift, bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨i3, _, hi3⟩
  step as ⟨i7, _, hi7⟩
  have la : a.val.length = 16 := a.property
  have lb : b.val.length = 16 := b.property
  have hw : 32 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hxy : (core.num.U128.from_le_bytes a).bv = (core.num.U128.from_le_bytes b).bv ↔
      a.val = b.val := by
    have ha := core.num.U128.from_le_bytes.step_spec a
    have hb := core.num.U128.from_le_bytes.step_spec b
    simp only [lift, WP.spec_ok] at ha hb
    constructor
    · intro h
      apply fromLEBytes_inj (by rw [la, lb])
      rw [ha, hb] at h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_cast, BitVec.toNat_cast] at this
    · intro h
      obtain rfl : a = b := (Array.eq_iff a b).2 h
      rfl
  generalize hd : (core.num.U128.from_le_bytes a ^^^ core.num.U128.from_le_bytes b).bv = d
  have hd0 : d = 0#128 ↔ a.val = b.val := by
    rw [← hxy, ← hd, UScalar.bv_xor]
    exact BitVec.xor_eq_zero_iff
  rw [← hd0, ← fold_eq_zero]
  have hr : ∀ s : U32, (UScalar.cast .Usize s).val = 0 ↔ UScalar.bv s = 0#32 := by
    intro s
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ s hw]
    exact (BitVec.toNat_eq (x := s.bv) (y := 0#32)).symm
  simp only [hr, UScalar.bv_or, UScalar.cast_bv_eq, hi3, hi7, hd]
  rfl

end rind.portable
