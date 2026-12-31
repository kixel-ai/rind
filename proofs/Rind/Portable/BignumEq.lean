module
public import Rind.Portable.CtEqual
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.portable

/-- The bitwise-or of a difference into an accumulator is zero exactly when
both are. -/
theorem or_xor_eq_zero (d a b : U64) : (d ||| (a ^^^ b)) = 0#u64 ↔ d = 0#u64 ∧ a = b := by
  have key : ∀ u v : U64, u = v ↔ u.val = v.val := fun u v => ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  rw [key, key d, key a b, UScalar.val_or, UScalar.val_xor]
  simp [Nat.or_eq_zero_iff, xor_eq_zero_iff]

/-- Equal numbers of equally many words are the same words. -/
theorem wordsNat_inj (x y : List U64) (hl : x.length = y.length) : wordsNat x = wordsNat y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have hm : x.map (·.val) = y.map (·.val) :=
    Nat.ofDigits_inj_of_len_eq (b := 2 ^ 64) (by norm_num) (by simp [hl])
      (fun l hl => by obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl; exact u.hBounds)
      (fun l hl => by obtain ⟨u, -, rfl⟩ := List.mem_map.mp hl; exact u.hBounds) h
  exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) hm

theorem bignum_eq_loop_spec (x y : Slice U64) (hl : x.length = y.length)
    (iter : core.ops.range.Range Std.Usize) (diff : U64)
    (he : iter.end.val = x.length) (hs : iter.start.val ≤ x.length)
    (hd : diff = 0#u64 ↔ ∀ j < iter.start.val, x.val[j]? = y.val[j]?) :
    low.portable.bignum_eq.bignum_eq_loop iter x y diff ⦃ d =>
      d = 0#u64 ↔ ∀ j < x.length, x.val[j]? = y.val[j]? ⦄ := by
  unfold low.portable.bignum_eq.bignum_eq_loop
  apply loop.spec_decr_nat (fun p => x.length - p.1.start.val)
    (fun p => p.1.end.val = x.length ∧ p.1.start.val ≤ x.length ∧
      (p.2 = 0#u64 ↔ ∀ j < p.1.start.val, x.val[j]? = y.val[j]?))
  · rintro ⟨rg, d⟩ ⟨he, hs, hd⟩
    simp only at he hs hd ⊢
    unfold low.portable.bignum_eq.bignum_eq_loop.body
    step as ⟨o, rg', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      have hx : rg.start.val < x.val.length := by simp only [Slice.length] at he; omega
      have hy : rg.start.val < y.val.length := by simp only [Slice.length] at he hl; omega
      simp only [low.portable.bignum_eq.word, core.slice.Slice.get, core.slice.index.Usize.get,
        core.option.Option.unwrap_or, bind_ok, lift, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hx,
        List.getElem?_eq_getElem hy, WP.spec_ok]
      refine ⟨by rw [he']; exact he, by omega, ?_, by omega⟩
      rw [hst, or_xor_eq_zero, hd]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h1 j hj
        · rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, h2]
      · intro h
        refine ⟨fun j hj => h j (by omega), ?_⟩
        have := h rg.start.val (by omega)
        rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] at this
        exact Option.some.inj this
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      have : rg.start.val = x.length := by omega
      rw [← this]
      exact hd
  · exact ⟨he, hs, hd⟩

/-- `bignum_eq`, on words of equal length, as X25519 and the NIST order dispatch call it. -/
@[step]
theorem bignum_eq_spec (x y : Slice U64) (hl : x.length = y.length) :
    low.portable.bignum_eq.bignum_eq x y ⦃ b => b = decide (wordsNat x.val = wordsNat y.val) ⦄ := by
  unfold low.portable.bignum_eq.bignum_eq
  have hxy : x.len = y.len := UScalar.eq_of_val_eq (by simpa [Slice.len, Slice.length] using hl)
  have hmax : core.cmp.impls.OrdUsize.max y.len y.len = y.len := UScalar.eq_of_val_eq (by simp)
  simp only [lift, bind_ok, hxy, hmax]
  step with bignum_eq_loop_spec x y hl { start := 0#usize, «end» := y.len } 0#u64
    (by simpa [Slice.len, Slice.length] using hl.symm) (by simp) (by simp) as ⟨d, hd⟩
  step as ⟨z, hz⟩
  simp only [low.ct.flag, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64,
    lift, bind_ok, WP.spec_ok]
  have hz1 : z &&& 1#u64 = 1#u64 ↔ d = 0#u64 := by
    have hd0 : d = 0#u64 ↔ d.val = 0 :=
      ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    rw [hd0]
    by_cases h0 : d.val = 0
    · have : z = 1#u64 := UScalar.eq_of_val_eq (by simp [hz, h0])
      simp [this, h0]; decide
    · have : z = 0#u64 := UScalar.eq_of_val_eq (by simp [hz, h0])
      simp [this, h0]
  rw [decide_eq_decide, hz1, hd, wordsNat_inj x.val y.val hl]
  constructor
  · intro h
    apply List.ext_getElem?
    intro j
    by_cases hj : j < x.length
    · exact h j hj
    · rw [List.getElem?_eq_none (by simp only [Slice.length] at hj; omega),
        List.getElem?_eq_none (by simp only [Slice.length] at hj hl; omega)]
  · rintro h j -
    rw [h]
end rind.portable
