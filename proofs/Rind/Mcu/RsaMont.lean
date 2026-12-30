module
public import Rind.Mcu.Mont
public import Rind.Mcu.Bignum
public import Rind.Mcu.Entry
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.mcu.rsa

/-!
# RSA's Montgomery products on the MCU's 32-bit limbs

`low::generic::mont`'s `mont_mul` and `mont_sqr` over `limb32`, at every
width RSA's keys take, to `MAX_WORDS`: each splits its 64-bit words into
limbs (`limbs`), runs the routines `Rind.Mcu.Mont` proves over them, and
joins the result's limbs back into words (`join`). The statement is
`Rind.Portable.RsaMont`'s, over the same words, so the RSA proofs
`admin/prove` writes from x86_64's for this target take it as the portable
ones take theirs, and it rests on no axiom beyond Lean's own three.
-/

namespace rind.mcu

/-- What a Montgomery product of `x` and `y` modulo `m` returns: a value
below `m`, as wide, that times `2^(64k)` is `x·y` modulo `m`. -/
def MontResult (x y m r : List U64) : Prop :=
  r.length = m.length ∧ wordsNat r < wordsNat m ∧
    wordsNat r * 2 ^ (64 * m.length) % wordsNat m = wordsNat x * wordsNat y % wordsNat m

/-- What a Montgomery product takes: `x` and `y` below the odd `m`, all as
wide, of at least two words and fewer than `2^32`, which RSA's key sizes
keep, and `n0`, which is `-m⁻¹ mod 2^64`. -/
def MontArgs (x y m : List U64) (n0 : U64) : Prop :=
  x.length = m.length ∧ y.length = m.length ∧ 2 ≤ m.length ∧ m.length < 2 ^ 32 ∧
    wordsNat m % 2 = 1 ∧ (wordsNat m * n0.val + 1) % 2 ^ 64 = 0 ∧
    wordsNat x < wordsNat m ∧ wordsNat y < wordsNat m

/-- rind's Montgomery multiplication and squaring at width `k` return their
results. -/
def MontProducts (k : Nat) : Prop :=
  (∀ z x y m : Slice U64, ∀ n0 : U64, m.length = k → z.length = k → MontArgs x.val y.val m.val n0 →
    low.generic.limb32.mont.mont_mul z x y m n0 ⦃ r => MontResult x.val y.val m.val r.val ⦄) ∧
  (∀ z x m : Slice U64, ∀ n0 : U64, m.length = k → z.length = k → MontArgs x.val x.val m.val n0 →
    low.generic.limb32.mont.mont_sqr z x m n0 ⦃ r => MontResult x.val x.val m.val r.val ⦄)

-- COPY-BEGIN limbs
/-! ## Words and limbs -/

/-- A word is its low limb and its high limb. -/
theorem word_limbs (w : Nat) (hw : w < 2 ^ 64) :
    w % 2 ^ 32 + 2 ^ 32 * (w >>> 32 % 2 ^ 32) = w := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Writing two limbs at `i` and `i + 1` extends the prefix up to `i` by them. -/
theorem take_set_two {α : Type} (l : List α) (i : Nat) (a b : α) (hi : i + 1 < l.length) :
    ((l.set i a).set (i + 1) b).take (i + 2) = l.take i ++ [a, b] := by
  rw [show i + 2 = (i + 1) + 1 by omega, take_set_succ' _ _ _ (by simp; omega),
    take_set_succ' _ _ _ (by omega)]
  simp

theorem limbs_loop_spec (x : Slice U64) (iter : core.ops.range.Range Usize) (b : Slice U32)
    (hend : iter.end.val = x.length) (hi : iter.start.val ≤ x.length) (hbl : b.length = 2 * x.length)
    (hinv : words32Nat (b.val.take (2 * iter.start.val)) = wordsNat (x.val.take iter.start.val)) :
    low.generic.limb32.limbs_loop iter x b ⦃ r =>
      r.length = 2 * x.length ∧ words32Nat r.val = wordsNat x.val ⦄ := by
  unfold low.generic.limb32.limbs_loop
  apply loop.spec_decr_nat (fun p => x.length - p.1.start.val)
    (fun p : core.ops.range.Range Usize × Slice U32 =>
      p.1.end.val = x.length ∧ p.1.start.val ≤ x.length ∧ p.2.length = 2 * x.length ∧
      words32Nat (p.2.val.take (2 * p.1.start.val)) = wordsNat (x.val.take p.1.start.val))
  · rintro ⟨it, v⟩ ⟨he, hs, hvl, hv⟩
    simp only at he hs hvl hv
    unfold low.generic.limb32.limbs_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have h0 : it.start.val = x.length := by
        split at hop
        · simp at hop
        · omega
      simp only [WP.spec_ok]
      have hvL : v.val.length = 2 * x.length := hvl
      have hxL : x.val.length = x.length := rfl
      rw [h0, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hv
      exact ⟨hvl, hv⟩
    | some j =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      rw [he] at hlt
      have hvL : v.val.length = 2 * x.length := hvl
      have hxL : x.val.length = x.length := rfl
      step as ⟨w, hw⟩
      step as ⟨i2, hi2⟩
      step as ⟨lo, hlo⟩
      step as ⟨v1, hv1⟩
      step as ⟨hi', hhi⟩
      step as ⟨i5, hi5⟩
      step as ⟨hi32, hhi32⟩
      step as ⟨v2, hv2⟩
      have hv2v : v2.val = (v.val.set (2 * it.start.val) lo).set (2 * it.start.val + 1) hi32 := by
        rw [hv2, hv1]; simp [Slice.set_val_eq, hi5, hi2]
      refine ⟨by rw [hend1, he], by scalar_tac, by simp only [Slice.length] at hvl ⊢; rw [hv2v]; simp [hvL],
        ?_, by rw [hst]; omega⟩
      rw [hst, show 2 * (it.start.val + 1) = 2 * it.start.val + 2 by ring, hv2v,
        take_set_two _ _ _ _ (by omega), words32Nat_append, words32Nat_cons, words32Nat_cons,
        words32Nat_nil, List.length_take, Nat.min_eq_left (by omega), hv,
        wordsNat_take_succ' _ _ (by omega)]
      have hlov : lo.val = w.val % 2 ^ 32 := by rw [hlo]; simp [UScalar.cast_val_eq]
      have hhiv : hi32.val = w.val >>> 32 % 2 ^ 32 := by
        rw [hhi32]; simp [UScalar.cast_val_eq, hhi]
      have hwv : w.val = x.val[it.start.val]!.val := by rw [hw, ← getElem!_pos]
      rw [hlov, hhiv, ← hwv, show 32 * (2 * it.start.val) = 64 * it.start.val by ring]
      have := word_limbs w.val w.hBounds
      linear_combination (2 ^ (64 * it.start.val) : Nat) * this
  · exact ⟨hend, hi, hbl, hinv⟩

/-- `limbs`: `x`'s words, as twice as many limbs, low first. -/
@[step]
theorem limbs_spec {N : Usize} (x : Slice U64) (buf : Array U32 N) (hN : 2 * x.length ≤ N.val) :
    low.generic.limb32.limbs x buf ⦃ r =>
      r.1.length = 2 * x.length ∧ words32Nat r.1.val = wordsNat x.val ⦄ := by
  unfold low.generic.limb32.limbs
  step as ⟨i1, hi1⟩
  step as ⟨b, back, hb, hbl, _⟩
  have hbL : b.length = 2 * x.length := by simp [hbl, hi1]
  step with limbs_loop_spec x { start := 0#usize, «end» := x.len } b (by simp) (by simp) hbL
    (by simp [words32Nat_nil, wordsNat_nil]) as ⟨r, hrl, hr⟩
  exact ⟨hrl, hr⟩

theorem join_loop_spec (x : Slice U32) (z0 : Slice U64) (iter : core.ops.range.Range Usize)
    (z : Slice U64) (hx : 2 * z0.length ≤ x.length)
    (hend : iter.end.val = z0.length) (hi : iter.start.val ≤ z0.length) (hzl : z.length = z0.length)
    (hinv : wordsNat (z.val.take iter.start.val) = words32Nat (x.val.take (2 * iter.start.val))) :
    low.generic.limb32.join_loop iter x z ⦃ r =>
      r.length = z0.length ∧ wordsNat r.val = words32Nat (x.val.take (2 * z0.length)) ⦄ := by
  unfold low.generic.limb32.join_loop
  apply loop.spec_decr_nat (fun p => z0.length - p.1.start.val)
    (fun p : core.ops.range.Range Usize × Slice U64 =>
      p.1.end.val = z0.length ∧ p.1.start.val ≤ z0.length ∧ p.2.length = z0.length ∧
      wordsNat (p.2.val.take p.1.start.val) = words32Nat (x.val.take (2 * p.1.start.val)))
  · rintro ⟨it, v⟩ ⟨he, hs, hvl, hv⟩
    simp only at he hs hvl hv
    unfold low.generic.limb32.join_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have h0 : it.start.val = z0.length := by
        split at hop
        · simp at hop
        · omega
      simp only [WP.spec_ok]
      have hvL : v.val.length = z0.length := hvl
      rw [h0, List.take_of_length_le (by omega)] at hv
      exact ⟨hvl, hv⟩
    | some j =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      rw [he] at hlt
      have hvL : v.val.length = z0.length := hvl
      have hxL : x.val.length = x.length := rfl
      step as ⟨i1, hi1⟩
      step as ⟨lo, hlo⟩
      step as ⟨lo64, hlo64⟩
      step as ⟨i4, hi4⟩
      step as ⟨hi', hhi⟩
      step as ⟨hi64, hhi64⟩
      step as ⟨sh, hsh⟩
      step as ⟨w, hw⟩
      step as ⟨v1, hv1⟩
      have hloV : lo64.val = x.val[2 * it.start.val]!.val := by
        rw [hlo64]; simp [hlo, hi1, ← getElem!_pos]
      have hhiV : hi64.val = x.val[2 * it.start.val + 1]!.val := by
        rw [hhi64]; simp [hhi, hi4, hi1, ← getElem!_pos]
      have hlt32 : lo64.val < 2 ^ 32 := by rw [hloV]; exact (x.val[2 * it.start.val]!).hBounds
      have hh32 : hi64.val < 2 ^ 32 := by rw [hhiV]; exact (x.val[2 * it.start.val + 1]!).hBounds
      have hwv : w.val = lo64.val + 2 ^ 32 * hi64.val := by
        have hshv : sh.val = hi64.val * 2 ^ 32 := by
          have hsize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
          rw [hsh, Nat.shiftLeft_eq, hsize, Nat.mod_eq_of_lt (by omega)]
        rw [hw, UScalar.val_or, hshv, ← Nat.shiftLeft_eq, Nat.lor_comm,
          ← Nat.shiftLeft_add_eq_or_of_lt hlt32, Nat.shiftLeft_eq]
        ring
      refine ⟨by rw [hend1, he], by scalar_tac, by simp only [Slice.length] at hvl ⊢; rw [hv1]; simp [hvL],
        ?_, by rw [hst]; omega⟩
      rw [hst, hv1, Slice.set_val_eq, take_set_succ' _ _ _ (by omega), wordsNat_append, wordsNat_cons,
        wordsNat_nil, List.length_take, Nat.min_eq_left (by omega), hv,
        show 2 * (it.start.val + 1) = 2 * it.start.val + 1 + 1 by ring,
        words32Nat_take_succ' _ _ (by omega), words32Nat_take_succ' _ _ (by omega), hwv, hloV, hhiV,
        show 64 * it.start.val = 32 * (2 * it.start.val) by ring,
        show 32 * (2 * it.start.val + 1) = 32 * (2 * it.start.val) + 32 by ring, pow_add]
      ring
  · exact ⟨hend, hi, hzl, hinv⟩

/-- `join`: `z`'s words from `x`'s limbs, for `x` at least twice as long. -/
@[step]
theorem join_spec (x : Slice U32) (z : Slice U64) (h : 2 * z.length ≤ x.length) :
    low.generic.limb32.join x z ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = words32Nat (x.val.take (2 * z.length)) ⦄ := by
  unfold low.generic.limb32.join
  step as ⟨i2, hi2⟩
  simp only [lift, bind_ok]
  have hn : (core.cmp.impls.OrdUsize.min z.len i2).val = z.length := by
    rw [core.cmp.impls.OrdUsize.min_val]; simp only [Slice.len_val, hi2]
    simp only [Slice.length] at h ⊢; omega
  exact join_loop_spec x z _ z h (by simp [hn]) (by simp) rfl (by simp [wordsNat_nil, words32Nat_nil])

-- COPY-END limbs
/-! ## The products -/

theorem separate_eq : low.generic.limb32.mont.SEPARATE = 16#usize := by
  unfold low.generic.limb32.mont.SEPARATE; rfl

/-- `n0`'s low limb is `-m⁻¹` modulo a limb, for `n0` that is it modulo a word. -/
theorem n0_limb {M n0 : Nat} (h : (M * n0 + 1) % 2 ^ 64 = 0) : (M * (n0 % 2 ^ 32) + 1) % 2 ^ 32 = 0 := by
  have h32 : (M * n0 + 1) % 2 ^ 32 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by norm_num), h, Nat.zero_mod]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  exact h32

/-- What a word-level product's arguments give its limbs. -/
theorem limb_args {x1 m1 : Slice U32} {x m : Slice U64} (hx1 : words32Nat x1.val = wordsNat x.val)
    (hm1 : words32Nat m1.val = wordsNat m.val) (hX : wordsNat x.val < wordsNat m.val) :
    words32Nat x1.val < words32Nat m1.val := by
  rw [hx1, hm1]; exact hX

/-- `mont_mul`: CIOS below `SEPARATE` limbs, and the whole product reduced
from there. -/
theorem mont_mul_spec (z x y m : Slice U64) (n0 : U64) (hz : z.length = m.length) (hk : m.length ≤ 128)
    (hargs : MontArgs x.val y.val m.val n0) :
    low.generic.limb32.mont.mont_mul z x y m n0 ⦃ r => MontResult x.val y.val m.val r.val ⦄ := by
  obtain ⟨hx, hy, hk2, -, -, hn0, hX, hY⟩ := hargs
  have hmL : m.val.length = m.length := rfl
  have hxL : x.length = m.length := hx
  have hyL : y.length = m.length := hy
  have hzL : z.val.length = m.length := hz
  unfold low.generic.limb32.mont.mont_mul
  step
  step
  step
  step
  step with limbs_spec x (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨x1, _, hx1l, hx1⟩
  step with limbs_spec y (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨y1, _, hy1l, hy1⟩
  step with limbs_spec m (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨m1, _, hm1l, hm1⟩
  step as ⟨n01, hn01⟩
  have hn01v : n01.val = n0.val % 2 ^ 32 := by rw [hn01]; simp [UScalar.cast_val_eq]
  have hm1L : m1.val.length = 2 * m.length := hm1l
  have hmlen : (Slice.len m1).val = 2 * m.length := by simp [hm1l]
  have hn0w : (words32Nat m1.val * n01.val + 1) % 2 ^ 32 = 0 := by rw [hm1, hn01v]; exact n0_limb hn0
  have hn0' : (m1.val[0]!.val * n01.val + 1) % 2 ^ 32 = 0 := by
    rw [← words32Nat_mod_limb _ (by omega), Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    exact hn0w
  have hX1 := limb_args hx1 hm1 hX
  have hY1 := limb_args hy1 hm1 hY
  have hMk : words32Nat m1.val < 2 ^ (32 * m1.length) := words32Nat_lt' m1.val
  have hpow : (2 : Nat) ^ (32 * m1.length) = 2 ^ (64 * m.length) := by rw [hm1l]; ring_nf
  rw [separate_eq]
  split
  · rename_i hn
    have hn' : m1.length < 16 := by simpa using hn
    step as ⟨i3, hi3⟩
    step as ⟨s, back, hs, hsl, hback⟩
    have hsv : s.val = List.replicate (m1.length + 2) 0#u32 := by
      have h258 : (258#usize).val = 258 := by simp
      rw [hs, hi3, Array.repeat_val, List.slice, List.drop_zero, Nat.sub_zero, List.take_replicate, h258,
        show (Slice.len m1).val = m1.length by simp, Nat.min_eq_left (by omega)]
    step with mont_mul_limbs_spec s x1 y1 m1 n01 (by omega) (by omega) (by omega) hsv (by scalar_tac) hY1 hn0'
      as ⟨s1, hs1l, hr, hrm⟩
    simp only [lift, bind_ok]
    have hs1L : s1.val.length = m1.length + 2 := hs1l
    have hbv : (back s1).to_slice.val.take m1.length = s1.val.take m1.length := by
      rw [Array.val_to_slice, hback, show m1.length = 0 + m1.length by simp,
        take_setSlice _ _ _ _ (by rw [hs1L, Array.repeat_val]; simp; omega) (by omega)]
      simp
    step with join_spec (back s1).to_slice z (by
      simp only [Slice.length]; rw [Array.val_to_slice, hback, List.length_setSlice!, Array.repeat_val]; simp; omega)
      as ⟨r, hrl, hrv⟩
    rw [hz, show 2 * m.length = m1.length by omega, hbv] at hrv
    refine ⟨by simpa using hrl.trans hz, ?_, ?_⟩ <;> rw [hrv, ← hm1]
    · exact hr
    · rw [hmL, ← hpow, hrm, hx1, hy1]
  · rename_i hn
    have hn' : 16 ≤ m1.length := by simpa using hn
    step as ⟨i3, hi3⟩
    step as ⟨t1, back, ht1, ht1l, hback⟩
    have ht1L : t1.length = 2 * m1.length := by rw [ht1l, hi3]; simp
    rw [karatsuba_mul_eq]
    have hT : words32Nat x1.val * words32Nat y1.val <
        2 ^ (32 * (2 * m1.length - m1.length)) * words32Nat m1.val := by
      rw [show 2 * m1.length - m1.length = m1.length by omega]
      calc words32Nat x1.val * words32Nat y1.val < words32Nat m1.val * words32Nat m1.val :=
            Nat.mul_lt_mul'' hX1 hY1
        _ ≤ 2 ^ (32 * m1.length) * words32Nat m1.val := Nat.mul_le_mul_right _ hMk.le
    have tail : ∀ t2 : Slice U32, t2.length = 2 * m1.length →
        words32Nat t2.val = words32Nat x1.val * words32Nat y1.val →
        (do
          let t3 ← low.generic.limb32.mont.redc t2 m1 n01
          let s2 ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice U32) t3 { start := Slice.len m1 }
          low.generic.limb32.join s2 z) ⦃ r => MontResult x.val y.val m.val r.val ⦄ := by
      intro t2 ht2l ht2
      step with redc_spec t2 m1 n01 (by omega) (by omega) hn0w (by rw [ht2, ht2l]; exact hT)
        as ⟨t3, ht3l, hr, hrm⟩
      rw [ht2l, show 2 * m1.length - m1.length = m1.length by omega] at hr hrm
      rw [ht2] at hrm
      step as ⟨s2, hs2, hs2l⟩
      have hs2L : s2.val.length = m1.length := by
        rw [show s2.val.length = s2.length from rfl, hs2l, ht3l, ht2l, show (Slice.len m1).val = m1.length by simp]
        omega
      step with join_spec s2 z (by omega) as ⟨r, hrl, hrv⟩
      rw [hz, show 2 * m.length = m1.length by omega, ← hs2L, List.take_length, hs2,
        show (Slice.len m1).val = m1.length by simp] at hrv
      refine ⟨by simpa using hrl.trans hz, ?_, ?_⟩ <;> rw [hrv, ← hm1]
      · exact hr
      · rw [hmL, ← hpow, hrm, hx1, hy1]
    split
    · rename_i hn2
      have hn2' : m1.length < 32 := by simpa using hn2
      simp only [lift, bind_ok, Array.to_slice_mut]
      have hin : (do
          let (t3, _) ← low.generic.limb32.mont.mul_limbs t1 x1 y1 (Std.Array.empty U32).to_slice
          ok t3) ⦃ t2 => t2.length = 2 * m1.length ∧ words32Nat t2.val = words32Nat x1.val * words32Nat y1.val ⦄ := by
        step with mul_limbs_spec m1.length t1 x1 y1 (Std.Array.empty U32).to_slice (by omega) (by omega) ht1L
          (by rw [mulNeed_small _ hn2']; omega) (by scalar_tac) as ⟨t2, s2, ht2l, _, ht2⟩
        exact ⟨ht2l, ht2⟩
      apply WP.spec_bind hin
      rintro t2 ⟨ht2l, ht2⟩
      exact tail t2 ht2l ht2
    · simp only [lift, bind_ok, Array.to_slice_mut]
      have hin : (do
          let (t3, _) ← low.generic.limb32.mont.mul_limbs t1 x1 y1 (Array.repeat 1088#usize 0#u32).to_slice
          ok t3) ⦃ t2 => t2.length = 2 * m1.length ∧ words32Nat t2.val = words32Nat x1.val * words32Nat y1.val ⦄ := by
        step with mul_limbs_spec m1.length t1 x1 y1 (Array.repeat 1088#usize 0#u32).to_slice (by omega) (by omega)
          ht1L (by
            simp only [Slice.length]; rw [Array.val_to_slice, Array.repeat_val, List.length_replicate]
            exact le_trans (mulNeed_le _ (by omega)) (by simp)) (by scalar_tac) as ⟨t2, s2, ht2l, _, ht2⟩
        exact ⟨ht2l, ht2⟩
      apply WP.spec_bind hin
      rintro t2 ⟨ht2l, ht2⟩
      exact tail t2 ht2l ht2

/-- `mont_sqr`: the whole square, reduced. -/
theorem mont_sqr_spec (z x m : Slice U64) (n0 : U64) (hz : z.length = m.length) (hk : m.length ≤ 128)
    (hargs : MontArgs x.val x.val m.val n0) :
    low.generic.limb32.mont.mont_sqr z x m n0 ⦃ r => MontResult x.val x.val m.val r.val ⦄ := by
  obtain ⟨hx, -, hk2, -, -, hn0, hX, -⟩ := hargs
  have hmL : m.val.length = m.length := rfl
  have hxL : x.length = m.length := hx
  have hzL : z.val.length = m.length := hz
  unfold low.generic.limb32.mont.mont_sqr
  step
  step
  step
  step with limbs_spec x (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨x1, _, hx1l, hx1⟩
  step with limbs_spec m (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨m1, _, hm1l, hm1⟩
  have hm1L : m1.val.length = 2 * m.length := hm1l
  have hmlen : (Slice.len m1).val = m1.length := by simp
  have hpow : (2 : Nat) ^ (32 * m1.length) = 2 ^ (64 * m.length) := by rw [hm1l]; ring_nf
  step as ⟨i2, hi2⟩
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨n01, hn01⟩
  have hn01v : n01.val = n0.val % 2 ^ 32 := by rw [hn01]; simp [UScalar.cast_val_eq]
  have hn0w : (words32Nat m1.val * n01.val + 1) % 2 ^ 32 = 0 := by rw [hm1, hn01v]; exact n0_limb hn0
  step with mont_sqr_limbs_spec s x1 m1 n01 (by omega) (by omega) (by omega) (by rw [hsl, hi2, hmlen])
    (limb_args hx1 hm1 hX) hn0w as ⟨s1, hs1l, hr, hrm⟩
  have hs1L : s1.val.length = 2 * m1.length := hs1l
  have hrep : (Array.repeat 512#usize 0#u32).val.length = 512 := by rw [Array.repeat_val, List.length_replicate]; rfl
  have hbv : (back s1).val = s1.val ++ (Array.repeat 512#usize 0#u32).val.drop (2 * m1.length) := by
    rw [hback, setSlice_eq _ _ _ (by rw [hs1L, hrep]; omega)]
    simp only [List.take_zero, List.nil_append, Nat.zero_add, hs1L]
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = s1.val.drop m1.length := by
    rw [hs2, Array.val_to_slice, hbv, hmlen, hi2, hmlen, List.slice, List.drop_append_of_le_length (by omega),
      show 2 * m1.length - m1.length = m1.length by omega, List.take_append_of_le_length (by simp; omega),
      List.take_of_length_le (by simp; omega)]
  step with join_spec s2 z (by simp only [Slice.length]; rw [hs2v, List.length_drop]; omega) as ⟨r, hrl, hrv⟩
  rw [hz, show 2 * m.length = m1.length by omega, hs2v, List.take_of_length_le (by simp; omega)] at hrv
  refine ⟨by simpa using hrl.trans hz, ?_, ?_⟩ <;> rw [hrv, ← hm1]
  · exact hr
  · rw [hmL, ← hpow, hrm, hx1]

/-- rind's Montgomery products on 32-bit limbs return their results at every
width to `MAX_WORDS`. -/
theorem mont_products {k : Nat} (hk : k ≤ 128) : MontProducts k :=
  ⟨fun z x y m n0 hm hz hargs => mont_mul_spec z x y m n0 (by rw [hz, hm]) (by omega) hargs,
    fun z x m n0 hm hz hargs => mont_sqr_spec z x m n0 (by rw [hz, hm]) (by omega) hargs⟩

/-- A 2048-bit modulus fills 32 words, 64 limbs, whose Montgomery products
the MCU runs on `low::generic::mont`'s routines, proven here. -/
theorem rsa2048_mont_products (N : Nat) (hN : N.size = 2048) : MontProducts ((N.size + 63) / 64) := by
  rw [hN]
  exact mont_products (by norm_num)

/-! ## What the RSA proofs assume of the code below them -/

/-- `Precompute::check` never gives a token here: pyca/verified-garbage's
routine needs x86_64 or aarch64. -/
theorem precompute_check_spec (_ : Runs) (bits : Usize) :
    low.generic.rsa_vg.Precompute.check bits ⦃ _ => True ⦄ := by
  simp [low.generic.rsa_vg.Precompute.check]

end rind.mcu
