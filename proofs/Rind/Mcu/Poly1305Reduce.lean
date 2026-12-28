module
public import Rind.Mcu.Funs
public import Rind.Mcu.Poly1305Radix
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The product and its carry chain

`dot` sums one column of the key matrix in 64 bits, with no wrap. Each
column then takes the carry of the one before it, leaving 26 bits and a
carry that still fits 32 bits.
-/

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)

abbrev five (a b c d e : U32) := Std.Array.make 5#usize [a,b,c,d,e]
abbrev four (a b c d : U32) := Std.Array.make 4#usize [a,b,c,d]

theorem five_0 (a b c d e : U32) :
    (five a b c d e).index_usize 0#usize = ok a := rfl
theorem five_1 (a b c d e : U32) :
    (five a b c d e).index_usize 1#usize = ok b := rfl
theorem five_2 (a b c d e : U32) :
    (five a b c d e).index_usize 2#usize = ok c := rfl
theorem five_3 (a b c d e : U32) :
    (five a b c d e).index_usize 3#usize = ok d := rfl
theorem five_4 (a b c d e : U32) :
    (five a b c d e).index_usize 4#usize = ok e := rfl
theorem four_0 (a b c d : U32) :
    (four a b c d).index_usize 0#usize = ok a := rfl
theorem four_1 (a b c d : U32) :
    (four a b c d).index_usize 1#usize = ok b := rfl
theorem four_2 (a b c d : U32) :
    (four a b c d).index_usize 2#usize = ok c := rfl
theorem four_3 (a b c d : U32) :
    (four a b c d).index_usize 3#usize = ok d := rfl

/-- One product of `dot`, which cannot wrap. -/
def wide (x y : U32) : U64 :=
  core.num.U64.wrapping_mul (core.convert.num.FromU64U32.from x) (core.convert.num.FromU64U32.from y)

theorem wide_val (x y : U32) : (wide x y).val = x.val * y.val := by
  simp only [wide, core.num.U64.wrapping_mul_val_eq, core.convert.num.FromU64U32.from_val_eq,
    UScalar.size, UScalarTy.numBits]
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by decide))

/-- The wrapping sum in `dot` is exact. -/
theorem dot_spec (a b c d e v w x y z : U32)
    (ha : a.val < inputBound) (hb : b.val < inputBound) (hc : c.val < inputBound)
    (hd : d.val < inputBound) (he : e.val < inputBound)
    (hv : v.val < 5*radix) (hw : w.val < 5*radix) (hx : x.val < 5*radix)
    (hy : y.val < 5*radix) (hz : z.val < 5*radix) :
    dot (five a b c d e) (five v w x y z) ⦃ n =>
      n.val = a.val*v.val + b.val*w.val + c.val*x.val + d.val*y.val + e.val*z.val ⦄ := by
  have hs := column_lt ha hb hc hd he hv hw hx hy hz
  let add := core.num.U64.wrapping_add
  have eq : dot (five a b c d e) (five v w x y z) =
      ok (add (add (add (add (wide a v) (wide b w)) (wide c x)) (wide d y)) (wide e z)) := by
    simp only [dot, five_0, five_1, five_2, five_3, five_4, mul, lift, bind_ok]
    rfl
  rw [eq, WP.spec_ok]
  simp only [add, core.num.U64.wrapping_add_val_eq, wide_val, UScalar.size, UScalarTy.numBits]
  unfold inputBound radix at hs
  omega

theorem mask_val (x : U32) : (x &&& MASK).val = x.val % radix := by
  rw [UScalar.val_and, show MASK.val = 2^26 - 1 by unfold MASK; rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- A column plus the carry into it. -/
def column (d : U64) (c : U32) : U64 :=
  core.num.U64.wrapping_add d (core.convert.num.FromU64U32.from c)

/-- The digit a column keeps, and the carry it passes on. -/
def digit (d : U64) : U32 := UScalar.cast .U32 d &&& MASK
def above (d : U64) : U32 := UScalar.cast .U32 (⟨d.bv >>> (26 : Nat)⟩ : U64)

theorem digit_val (d : U64) : (digit d).val = d.val % radix := by
  rw [digit, mask_val, UScalar.cast_val_eq]
  simp only [UScalarTy.numBits, radix]
  omega

theorem above_val (d : U64) (h : d.val < 2^58) : (above d).val = d.val / radix := by
  have shr : (⟨d.bv >>> (26 : Nat)⟩ : U64).val = d.val / 2^26 := by
    simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [above, UScalar.cast_val_eq, shr]
  simp only [UScalarTy.numBits, radix]
  omega

/-- No column wraps when the carry comes in, nor its carry out. -/
theorem column_val (d : U64) (c : U32) (n : Nat) (hd : d.val = n) (hn : n < columnBound) :
    (column d c).val = n + c.val ∧ (column d c).val < 2^58 := by
  have hc := c.hBounds
  simp only [UScalarTy.numBits] at hc
  unfold columnBound inputBound radix at hn
  simp only [column, core.num.U64.wrapping_add_val_eq, core.convert.num.FromU64U32.from_val_eq,
    UScalar.size, UScalarTy.numBits, hd]
  omega

/-- A literal array exposes the five words without any bounds hypotheses. -/
def nums (a b c d e : U32) : Limbs := ⟨a.val,b.val,c.val,d.val,e.val⟩

def represents (xs : Std.Array U32 5#usize) (h : Limbs) : Prop :=
  ∃ a b c d e, xs = five a b c d e ∧ nums a b c d e = h

def fiveTimes (x : U32) := core.num.U32.wrapping_mul x 5#u32

theorem fiveTimes_val (x : U32) (hx : x.val < radix) : (fiveTimes x).val = 5*x.val := by
  unfold fiveTimes
  rw [core.num.U32.wrapping_mul_val_eq]
  simp only [UScalar.size, UScalarTy.numBits, show (5#u32).val = 5 from rfl]
  unfold radix at hx
  omega

/-- Fold the last carry at 2^130, then propagate one more carry out of word zero. -/
theorem fold_spec (o₀ o₁ o₂ o₃ o₄ c : U32) (t : Limbs)
    (ha : t.a < columnBound) (hb : t.b < columnBound) (hc : t.c < columnBound)
    (hd : t.d < columnBound) (he : t.e < 5*inputBound*radix)
    (ho : let b := t.b + t.a / radix
          let d := t.d + (t.c + b / radix) / radix
          let e := t.e + d / radix
          o₀.val = t.a % radix ∧ o₁.val = b % radix ∧ o₂.val = (t.c + b / radix) % radix ∧
            o₃.val = d % radix ∧ o₄.val = e % radix ∧ c.val = e / radix) :
    let a := core.num.U32.wrapping_add o₀ (fiveTimes c)
    let b := core.num.U32.wrapping_add o₁ ⟨a.bv >>> (26 : Nat)⟩
    represents (five (a &&& MASK) b o₂ o₃ o₄) (carry t) := by
  intro a b
  have bound := (carry_bounds t ha hb hc hd he).2.2.2.2.1
  dsimp only at ho bound
  obtain ⟨h₀,h₁,h₂,h₃,h₄,hc'⟩ := ho
  have hav : a.val = o₀.val + 5*c.val := by
    simp only [a, fiveTimes, core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq,
      UScalar.size, UScalarTy.numBits, show (5#u32).val = 5 from rfl, h₀,hc']
    omega
  have hbv : b.val = o₁.val + a.val / radix := by
    have shr : (⟨a.bv >>> (26 : Nat)⟩ : U32).val = a.val / radix := by
      simp only [UScalar.val, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, radix]
    unfold b
    rw [core.num.U32.wrapping_add_val_eq, shr]
    apply Nat.mod_eq_of_lt
    have hw := a.hBounds
    simp only [UScalar.size, UScalarTy.numBits, h₁, radix] at hw ⊢
    omega
  refine ⟨_,_,_,_,_,rfl,?_⟩
  simp only [nums, mask_val, hbv, hav, h₀,h₁,h₂,h₃,h₄,hc', carry]

/-- The five translated columns and their carry chain give exactly the
radix-26 computation of `product`. -/
theorem reduce_spec (a b c d e v w x y z : U32)
    (ha : a.val < inputBound) (hb : b.val < inputBound) (hc : c.val < inputBound)
    (hd : d.val < inputBound) (he : e.val < inputBound) (hr : Tight (nums v w x y z)) :
    reduce (five a b c d e) (five v w x y z)
      (four (fiveTimes w) (fiveTimes x) (fiveTimes y) (fiveTimes z)) ⦃ r =>
      represents r (carry (columns (nums a b c d e) (nums v w x y z))) ⦄ := by
  let t := columns (nums a b c d e) (nums v w x y z)
  obtain ⟨hta,htb,htc,htd,hte⟩ := columns_lt (nums a b c d e) (nums v w x y z)
    ⟨ha,hb,hc,hd,he⟩ hr
  simp only [Tight, nums] at hr
  obtain ⟨hv,hw,hx,hy,hz⟩ := hr
  have sw := fiveTimes_val _ hw
  have sx := fiveTimes_val _ hx
  have sy := fiveTimes_val _ hy
  have sz := fiveTimes_val _ hz
  simp only [reduce, five_0, five_1, five_2, five_3, five_4, four_0, four_1, four_2, four_3, bind_ok]
  apply WP.spec_bind (dot_spec a b c d e v (fiveTimes z) (fiveTimes y) (fiveTimes x) (fiveTimes w)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  intro d0 h0
  rw [sz, sy, sx, sw] at h0
  apply WP.spec_bind (dot_spec a b c d e w v (fiveTimes z) (fiveTimes y) (fiveTimes x)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  intro d1 h1
  rw [sz, sy, sx] at h1
  apply WP.spec_bind (dot_spec a b c d e x w v (fiveTimes z) (fiveTimes y)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  intro d2 h2
  rw [sz, sy] at h2
  apply WP.spec_bind (dot_spec a b c d e y x w v (fiveTimes z)
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  intro d3 h3
  rw [sz] at h3
  apply WP.spec_bind (dot_spec a b c d e z y x w v
    ha hb hc hd he (by omega) (by omega) (by omega) (by omega) (by omega))
  intro d4 h4
  have b0 : d0.val < 2^58 := h0.trans_lt (lt_trans hta (by decide))
  obtain ⟨e1,b1⟩ := column_val d1 (above d0) t.b h1 htb
  obtain ⟨e2,b2⟩ := column_val d2 (above (column d1 (above d0))) t.c h2 htc
  obtain ⟨e3,b3⟩ := column_val d3 (above (column d2 (above (column d1 (above d0))))) t.d h3 htd
  obtain ⟨e4,b4⟩ := column_val d4
    (above (column d3 (above (column d2 (above (column d1 (above d0))))))) t.e h4 (lt_trans hte (by decide))
  have shr (u : U32) : (u >>> 26#i32) = ok (⟨u.bv >>> (26 : Nat)⟩ : U32) := rfl
  have shr' (u : U64) : (u >>> 26#i32) = ok (⟨u.bv >>> (26 : Nat)⟩ : U64) := rfl
  simp only [times5, lift, bind_ok, shr, shr', WP.spec_ok]
  apply fold_spec (digit d0) (digit (column d1 (above d0))) (digit (column d2 (above (column d1 (above d0)))))
    (digit (column d3 (above (column d2 (above (column d1 (above d0)))))))
    (digit (column d4 (above (column d3 (above (column d2 (above (column d1 (above d0)))))))))
    (above (column d4 (above (column d3 (above (column d2 (above (column d1 (above d0)))))))))
    t hta htb htc htd hte
  have h0' : d0.val = t.a := h0
  simp only [digit_val, above_val _ b4, above_val _ b3, above_val _ b2, above_val _ b1, above_val _ b0,
    e4, e3, e2, e1, h0', and_self]

end rind.mcu.poly
