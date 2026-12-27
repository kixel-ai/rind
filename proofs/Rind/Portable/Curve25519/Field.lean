module
public import Rind.Portable.Curve25519.Fiat
public import Rind.Portable.X25519Bytes
public import Rind.X25519Ladder
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::portable::curve25519`'s field

rind's wrappers around fiat-crypto's field operations, on residues modulo
2²⁵⁵ - 19: the conversions to and from four 64-bit words, the inverse and
square root powers, and the conditional swap. Each takes and returns limbs
within the bounds that its Rust type names.

`admin/prove` writes the 32-bit copies of this file and of those over it.
-/

namespace rind.portable

local notation "F" => ZMod p25519

/-! ## Words -/

/-- `to_bytes` is `mid::util::u64x4_to_little_endian`, whose code it copies. -/
theorem to_bytes_eq (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w = mid.util.u64x4_to_little_endian w := by
  unfold low.portable.curve25519.to_bytes mid.util.u64x4_to_little_endian
    low.portable.curve25519.to_bytes_loop mid.util.u64x4_to_little_endian_loop
    low.portable.curve25519.to_bytes_loop.body mid.util.u64x4_to_little_endian_loop.body
  rfl

/-- `from_bytes` is `mid::util::little_endian_to_u64x4`, whose code it copies. -/
theorem from_bytes_eq (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b = mid.util.little_endian_to_u64x4 b := by
  unfold low.portable.curve25519.from_bytes mid.util.little_endian_to_u64x4
    low.portable.curve25519.from_bytes_loop mid.util.little_endian_to_u64x4_loop
    low.portable.curve25519.from_bytes_loop.body mid.util.little_endian_to_u64x4_loop.body
  rfl

@[step]
theorem portable_to_bytes_spec (w : Std.Array U64 4#usize) :
    low.portable.curve25519.to_bytes w ⦃ b => leNat b.val = wordsNat w.val ⦄ := by
  rw [to_bytes_eq]
  exact u64x4_to_le_spec w

@[step]
theorem portable_from_bytes_spec (b : Std.Array U8 32#usize) :
    low.portable.curve25519.from_bytes b ⦃ w => wordsNat w.val = leNat b.val ⦄ := by
  rw [from_bytes_eq]
  exact le_to_u64x4_spec b

/-- Clearing the top bit of 32 bytes reduces their number modulo 2²⁵⁵. -/
theorem leNat_mask (b : Std.Array U8 32#usize) (t : U8) (ht : t.val = b.val[31]!.val % 2 ^ 7) :
    leNat (b.val.set 31 t) = leNat b.val % 2 ^ 255 := by
  have hl : b.val.length = 32 := b.property
  have hs : ∀ v : U8, leNat (b.val.set 31 v) = leNat (b.val.take 31) + 2 ^ 248 * v.val := by
    intro v
    rw [List.set_eq_take_append_cons_drop, ite_eq_left (by omega), List.drop_of_length_le (by omega), leNat, List.map_append,
      Nat.ofDigits_append]
    simp [leNat, hl]
  have hb : b.val = b.val.set 31 b.val[31]! := by
    rw [getElem!_pos b.val 31 (by omega), List.set_getElem_self]
  have hlt : leNat (b.val.take 31) < 2 ^ 248 := by
    have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := (b.val.take 31).map (·.val)) (by norm_num)
      (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.hBounds)
    simpa [leNat, hl] using this
  conv_rhs => rw [hb]
  rw [hs, hs, ht]
  omega

@[step]
theorem from_words_spec (w : Std.Array U64 4#usize) :
    low.portable.curve25519.from_words w ⦃ r =>
      Tight r ∧ fe r = ((wordsNat w.val % 2 ^ 255 : Nat) : F) ⦄ := by
  unfold low.portable.curve25519.from_words
  step as ⟨b, hb⟩
  have hl : b.val.length = 32 := b.property
  step as ⟨i, hi⟩
  step as ⟨t, ht⟩
  step as ⟨b1, hb1⟩
  have ht' : t.val = b.val[31]!.val % 2 ^ 7 := by
    rw [ht, hi, UScalar.val_and, show (127#u8 : U8).val = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, getElem!_pos b.val 31 (by omega)]
  have h31 : b1.val[31]!.val ≤ 0x7f := by
    rw [hb1, Std.Array.set_val_eq, UScalar.ofNatCore_val_eq, getElem!_pos _ 31 (by simp [hl]),
      List.getElem_set_self, ht']
    omega
  step as ⟨r, hr, e⟩
  refine ⟨hr, ?_⟩
  rw [e, hb1, Std.Array.set_val_eq, ← hb, ← leNat_mask b t ht']
  rfl

@[step]
theorem to_words_spec (x : Fe) (hx : Tight x) :
    low.portable.curve25519.to_words x ⦃ w => wordsNat w.val = (fe x).val ⦄ := by
  unfold low.portable.curve25519.to_words
  step as ⟨b, hb⟩
  step as ⟨w, hw⟩
  rw [hw, hb]

/-! ## Operations -/

@[step]
theorem mul_spec (x y : Fe) (hx : Loose x) (hy : Loose y) :
    low.portable.curve25519.mul x y ⦃ r => Tight r ∧ fe r = fe x * fe y ⦄ :=
  fiat_25519_carry_mul_spec _ x y hx hy

@[step]
theorem mul_tt_spec (x y : Fe) (hx : Tight x) (hy : Tight y) :
    low.portable.curve25519.mul_tt x y ⦃ r => Tight r ∧ fe r = fe x * fe y ⦄ :=
  mul_spec x y hx.loose hy.loose

@[step]
theorem sq_spec (x : Fe) (hx : Loose x) :
    low.portable.curve25519.sq x ⦃ r => Tight r ∧ fe r = fe x ^ 2 ⦄ := by
  rw [pow_two]
  exact fiat_25519_carry_square_spec _ x hx

@[step]
theorem sq_t_spec (x : Fe) (hx : Tight x) :
    low.portable.curve25519.sq_t x ⦃ r => Tight r ∧ fe r = fe x ^ 2 ⦄ :=
  sq_spec x hx.loose

@[step]
theorem add_spec (x y : Fe) (hx : Tight x) (hy : Tight y) :
    low.portable.curve25519.add x y ⦃ r => Loose r ∧ fe r = fe x + fe y ⦄ :=
  fiat_25519_add_spec _ x y hx hy

@[step]
theorem sub_spec (x y : Fe) (hx : Tight x) (hy : Tight y) :
    low.portable.curve25519.sub x y ⦃ r => Loose r ∧ fe r = fe x - fe y ⦄ :=
  fiat_25519_sub_spec _ x y hx hy

@[step]
theorem carry_spec (x : Fe) (hx : Loose x) :
    low.portable.curve25519.carry x ⦃ r => Tight r ∧ fe r = fe x ⦄ :=
  fiat_25519_carry_spec _ x hx

@[step]
theorem neg_spec (x : Fe) (hx : Tight x) :
    low.portable.curve25519.neg x ⦃ r => Tight r ∧ fe r = -fe x ⦄ := by
  unfold low.portable.curve25519.neg
  step as ⟨r, hr, e⟩
  step as ⟨s, hs, e'⟩
  exact ⟨hs, by rw [e', e]⟩

theorem zero_tight : Tight low.portable.curve25519.ZERO := by
  unfold low.portable.curve25519.ZERO Tight
  decide +kernel

@[simp]
theorem fe_zero : fe low.portable.curve25519.ZERO = 0 := by
  unfold low.portable.curve25519.ZERO
  decide +kernel

@[step]
theorem one_spec : low.portable.curve25519.ONE ⦃ r => Tight r ∧ fe r = 1 ⦄ := by
  unfold low.portable.curve25519.ONE
  step as ⟨r, hr⟩
  subst hr
  exact ⟨by unfold Tight; decide +kernel, by decide +kernel⟩

/-! ## Powers -/

@[step]
theorem sq_n_spec (x : Fe) (n : Usize) (hn : 1 ≤ n.val) (hx : Tight x) :
    low.portable.curve25519.sq_n x n ⦃ r => Tight r ∧ fe r = fe x ^ 2 ^ n.val ⦄ := by
  unfold low.portable.curve25519.sq_n
  step as ⟨r, hr, e⟩
  unfold low.portable.curve25519.sq_n_loop
  apply loop.spec_decr_nat (fun s => n.val - s.2.val)
    (fun s => s.2.val ≤ n.val ∧ Tight s.1 ∧ fe s.1 = fe x ^ 2 ^ s.2.val)
  · rintro ⟨r, i⟩ ⟨hi, hr, e⟩
    dsimp only at hi hr e ⊢
    unfold low.portable.curve25519.sq_n_loop.body
    split
    · step as ⟨r1, hr1, e1⟩
      step as ⟨i1, hi1⟩
      exact ⟨by scalar_tac, hr1, by rw [e1, e, ← pow_mul, hi1, pow_succ], by scalar_tac⟩
    · have : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hr, this ▸ e⟩
  · exact ⟨hn, hr, by simpa using e⟩

/-- One link of the addition chain. -/
theorem pow_link (x : F) (a b : Nat) :
    (x ^ (2 ^ a - 1)) ^ 2 ^ b * x ^ (2 ^ b - 1) = x ^ (2 ^ (a + b) - 1) := by
  rw [← pow_mul, ← pow_add]
  congr 1
  have := Nat.one_le_two_pow (n := a)
  have := Nat.one_le_two_pow (n := b)
  have := Nat.one_le_two_pow (n := a + b)
  zify [*]
  ring

@[step]
theorem pow_2_250_1_spec (x : Fe) (hx : Tight x) :
    low.portable.curve25519.pow_2_250_1 x ⦃ r x11 =>
      Tight r ∧ fe r = fe x ^ (2 ^ 250 - 1) ∧ Tight x11 ∧ fe x11 = fe x ^ 11 ⦄ := by
  unfold low.portable.curve25519.pow_2_250_1
  step as ⟨x2, _, h2⟩
  step as ⟨t, _, h8⟩
  step as ⟨x9, _, h9⟩
  step as ⟨x11, h11t, h11⟩
  step as ⟨t, _, h22⟩
  step as ⟨e5, _, h5⟩
  step as ⟨t, _, h⟩
  step as ⟨e10, _, h10⟩
  step as ⟨t, _, h'⟩
  step as ⟨e20, _, h20⟩
  step as ⟨t, _, h''⟩
  step as ⟨e40, _, h40⟩
  step as ⟨t, _, h3⟩
  step as ⟨e50, _, h50⟩
  step as ⟨t, _, h4⟩
  step as ⟨e100, _, h100⟩
  step as ⟨t, _, h6⟩
  step as ⟨e200, _, h200⟩
  step as ⟨t, _, h7⟩
  step as ⟨e250, h250t, h250⟩
  have k11 : fe x11 = fe x ^ 11 := by rw [h11, h9, h8, h2]; ring
  have k5 : fe e5 = fe x ^ (2 ^ 5 - 1) := by rw [h5, h22, h9, h8, h2, k11]; ring
  have k10 : fe e10 = fe x ^ (2 ^ 10 - 1) := by rw [h10, h, k5, pow_link]
  have k20 : fe e20 = fe x ^ (2 ^ 20 - 1) := by rw [h20, h', k10, pow_link]
  have k40 : fe e40 = fe x ^ (2 ^ 40 - 1) := by rw [h40, h'', k20, pow_link]
  have k50 : fe e50 = fe x ^ (2 ^ 50 - 1) := by rw [h50, h3, k40, k10, pow_link]
  have k100 : fe e100 = fe x ^ (2 ^ 100 - 1) := by rw [h100, h4, k50, pow_link]
  have k200 : fe e200 = fe x ^ (2 ^ 200 - 1) := by rw [h200, h6, k100, pow_link]
  have k250 : fe e250 = fe x ^ (2 ^ 250 - 1) := by rw [h250, h7, k200, k50, pow_link]
  exact ⟨h250t, k250, h11t, k11⟩

@[step]
theorem invert_spec (x : Fe) (hx : Tight x) :
    low.portable.curve25519.invert x ⦃ r => Tight r ∧ fe r = (fe x)⁻¹ ⦄ := by
  unfold low.portable.curve25519.invert
  step as ⟨e250, x11, h250, k250, h11, k11⟩
  step as ⟨t, _, h⟩
  step as ⟨r, hr, e⟩
  refine ⟨hr, ?_⟩
  have h' := montgomery.XZ.toU_eq_mul_pow_sub_two ⟨1, fe x⟩
  rw [montgomery.XZ.toU, one_div, one_mul] at h'
  rw [e, h, k250, k11, ← pow_mul, ← pow_add, h']
  rfl

/-! ## Selection and bits -/

theorem xor_and_mask (b : Bool) (m x y : Limb) (hm : m.bv = if b then BitVec.allOnes _ else 0#_) :
    x ^^^ (m &&& (x ^^^ y)) = (if b then y else x) ∧
      y ^^^ (m &&& (x ^^^ y)) = (if b then x else y) := by
  constructor <;> apply (UScalar.eq_equiv_bv_eq _ _).mpr <;>
    simp only [UScalar.bv_xor, UScalar.bv_and, hm] <;> cases b <;>
    simp only [Bool.false_eq_true, reduceIte, BitVec.zero_and, BitVec.allOnes_and]
  · exact BitVec.xor_zero
  · exact (BitVec.xor_assoc ..).symm.trans (by rw [BitVec.xor_self]; exact BitVec.zero_xor)
  · exact BitVec.xor_zero
  · rw [BitVec.xor_comm x.bv]
    exact (BitVec.xor_assoc ..).symm.trans (by rw [BitVec.xor_self]; exact BitVec.zero_xor)

theorem fe_ext {x y : Fe} (h : ∀ j < nLimbs, x.val[j]! = y.val[j]!) : x = y := by
  have hx : x.val.length = nLimbs := x.property
  have hy : y.val.length = nLimbs := y.property
  refine Std.Array.ext _ _ (List.ext_getElem (l₁ := x.val) (l₂ := y.val) (hx.trans hy.symm) fun j h1 h2 => ?_)
  rw [← getElem!_pos, ← getElem!_pos]
  exact h j (hx ▸ h1)

theorem testBit_words (w : List U64) (hl : w.length = 4) (i : Nat) (hi : i < 256) :
    (wordsNat w).testBit i = w[i / 64]!.val.testBit (i % 64) := by
  have h : ∀ (a : U64) (n i : Nat),
      (a.val + 2 ^ 64 * n).testBit i = if i < 64 then a.val.testBit i else n.testBit (i - 64) := by
    intro a n i
    rw [add_comm]
    exact Nat.testBit_two_pow_mul_add _ a.hBounds _
  rw [wordsNat_four w hl]
  simp only [h]
  split
  · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]
  split
  · rw [show i / 64 = 1 by omega, show i % 64 = i - 64 by omega]
  split
  · rw [show i / 64 = 2 by omega, show i % 64 = i - 64 - 64 by omega]
  · rw [show i / 64 = 3 by omega, show i % 64 = i - 64 - 64 - 64 by omega]

end rind.portable
