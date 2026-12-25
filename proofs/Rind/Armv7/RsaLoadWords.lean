module
public import Rind.Armv7.RsaProducts
public import Rind.Armv7.RsaPublic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa rind.armv7.limb32

/-!
# The word routines loading an RSA private key runs on armv7

`low::generic::bignum`'s conditional subtraction and bit length, and
`low::generic::mont`'s montifier over 32-bit limbs, at the bounds the
translation needs. They state results, not timing.
-/

namespace rind.armv7

/-! ## `bignum_optsub` -/

/-- `x - y` when `p` is not zero, wrapped at `z`'s width, and `x` when it is. -/
@[step]
theorem bignum_optsub_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.generic.bignum.bignum_optsub z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  unfold low.generic.bignum.bignum_optsub
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 z x hx.symm as ⟨z1, hz1⟩
  subst z1
  step with bignum_nonzero_spec p as ⟨b, hb⟩
  have hb1 : b.val ≤ 1 := by rw [hb]; split <;> omega
  step with bignum_mask_spec b hb1 as ⟨keep, hkeep⟩
  step with sub_masked_spec x y keep b.val hb1 hkeep (by omega) as ⟨bw, d, hdl, hbw, hd⟩
  refine ⟨by omega, ?_⟩
  have hdlt := wordsNat_lt' d.val
  have hxlt := wordsNat_lt' x.val
  have hylt := wordsNat_lt' y.val
  rw [show d.val.length = z.length from hdl.trans hx] at hdlt
  rw [show x.val.length = z.length from hx] at hxlt
  rw [show y.val.length = z.length from hy] at hylt
  rw [hx, show (2 : Int) ^ (64 * z.length) = ((2 ^ (64 * z.length) : Nat) : Int) by push_cast; rfl] at hd
  generalize 2 ^ (64 * z.length) = K at *
  by_cases hp : p.val = 0
  · rw [ite_eq_left hp] at hb ⊢
    rw [hb] at hd
    rcases (by omega : bw.val = 0 ∨ bw.val = 1) with h0 | h0 <;> rw [h0] at hd <;> push_cast at hd <;> omega
  · rw [ite_eq_right hp] at hb ⊢
    rw [hb] at hd
    rcases (by omega : bw.val = 0 ∨ bw.val = 1) with h0 | h0 <;> rw [h0] at hd <;> push_cast at hd <;>
      split <;> omega

/-! ## `bignum_bitsize` -/

/-- The bit length of a value from that of its high part. -/
private theorem size_div {n h : Nat} (hn : n / 2 ^ h ≠ 0) : n.size = (n / 2 ^ h).size + h := by
  have hs : 0 < (n / 2 ^ h).size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1 : 2 ^ ((n / 2 ^ h).size - 1) ≤ n / 2 ^ h := Nat.lt_size.mp (by omega)
  have h2 : n / 2 ^ h < 2 ^ (n / 2 ^ h).size := Nat.lt_size_self _
  apply le_antisymm
  · rw [Nat.size_le, pow_add]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp h2
  · have : 2 ^ ((n / 2 ^ h).size - 1 + h) ≤ n := by
      rw [pow_add]
      exact (Nat.le_div_iff_mul_le (by positivity)).mp h1
    have := Nat.lt_size.mpr this
    omega

/-- `word_bits`: 64 less the leading zeros. -/
@[step]
theorem word_bits_spec (w : U64) :
    low.generic.bignum.word_bits w ⦃ r => r.val = w.val.size ⦄ := by
  unfold low.generic.bignum.word_bits low.generic.bignum.word_bits_loop
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  simp only [bind_ok]
  apply WP.spec_bind (Pₘ := fun r : U64 × U64 =>
    r.1.val < 2 ∧ r.2.val < 64 ∧ w.val.size = r.2.val + r.1.val.size)
  · apply loop.spec_decr_nat (fun s => s.1.rest.length)
      (fun s : core.array.iter.IntoIter U64 6#usize × U64 × U64 => ∃ k ≤ 6,
        s.1.rest.map (·.val) = (List.range k).reverse.map (2 ^ ·) ∧ s.2.1.val < 2 ^ 2 ^ k ∧
          s.2.2.val % 2 ^ k = 0 ∧ s.2.2.val < 64 ∧ w.val.size = s.2.2.val + s.2.1.val.size)
    · rintro ⟨it, left, bits⟩ ⟨k, hk, hrest, hl, hbm, hb, h⟩
      simp only at hrest hl hbm hb h
      simp only [low.generic.bignum.word_bits_loop.body,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]
      cases hr : it.rest with
      | nil =>
        rw [hr] at hrest
        have hk0 : k = 0 := by have := congrArg List.length hrest; simpa using this.symm
        subst hk0
        simp only [bind_ok]
        apply (WP.spec_ok _).mpr
        exact ⟨by simpa using hl, hb, h⟩
      | cons half xs =>
        rw [hr] at hrest
        obtain _ | k := k
        · simp at hrest
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.map_cons, List.cons.injEq] at hrest
        obtain ⟨hhalf, hxs⟩ := hrest
        have hhalf64 : half.val < 64 := by
          rw [hhalf]
          calc 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
            _ < 64 := by decide
        simp only [bind_ok]
        step as ⟨i, hi⟩
        step with bignum_nonzero_spec i as ⟨high, hhigh⟩
        have hh1 : high.val ≤ 1 := by rw [hhigh]; split <;> omega
        step with bignum_mask_spec high hh1 as ⟨m, hm⟩
        simp only [lift, bind_ok]
        step with bignum_select_spec high i left hh1 as ⟨left1, hleft1⟩
        have hiv : i.val = left.val / 2 ^ 2 ^ k := by rw [hi, Nat.shiftRight_eq_div_pow, hhalf]
        have hor : (bits ||| (half &&& m)).val = bits.val + high.val * 2 ^ k := by
          rw [UScalar.val_or, hm, hhalf]
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hbm
          have : high.val * 2 ^ k < 2 ^ (k + 1) := by
            rw [pow_succ]
            have := Nat.mul_le_mul_right (2 ^ k) hh1
            have := Nat.two_pow_pos k
            omega
          rw [hq, Nat.two_pow_add_eq_or_of_lt this]
        have hb64 : bits.val + 2 ^ k < 64 := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hbm
          have hk5 : k ≤ 5 := by omega
          rw [hq] at hb ⊢
          interval_cases k <;> omega
        have hdvd : 2 ^ k ∣ bits.val := (pow_dvd_pow 2 (Nat.le_succ k)).trans (Nat.dvd_of_mod_eq_zero hbm)
        refine ⟨⟨k, by omega, hxs, ?_, ?_, ?_, ?_⟩, by simp⟩
        · rw [hleft1]
          by_cases hz : i.val = 0
          · rw [hhigh, ite_eq_left hz, ite_eq_right (by decide)]
            rw [hiv, Nat.div_eq_zero_iff] at hz
            exact hz.resolve_left (by positivity)
          · rw [hhigh, ite_eq_right hz, ite_eq_left rfl, hiv]
            apply Nat.div_lt_of_lt_mul
            rw [← pow_add]
            exact hl.trans_eq (by rw [pow_succ 2 k, mul_two])
        · rw [hor]
          exact Nat.mod_eq_zero_of_dvd (dvd_add hdvd (Dvd.intro_left _ rfl))
        · rw [hor]
          have := Nat.mul_le_mul_right (2 ^ k) hh1
          omega
        · rw [hor, hleft1]
          by_cases hz : i.val = 0
          · rw [hhigh, ite_eq_left hz, ite_eq_right (by decide), zero_mul, add_zero]
            exact h
          · rw [hhigh, ite_eq_right hz, ite_eq_left rfl, one_mul, h, hiv]
            rw [hiv] at hz
            rw [size_div hz]
            ring
    · exact ⟨6, le_rfl, by rfl, by simpa using w.hBounds, by simp, by simp, by simp⟩
  · rintro ⟨left, bits⟩ ⟨hl, hb, h⟩
    replace hl : left.val < 2 := hl
    replace hb : bits.val < 64 := hb
    replace h : w.val.size = bits.val + left.val.size := h
    apply (WP.spec_ok _).mpr
    simp only [core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits]
    have hs : left.val.size = left.val := by
      rcases (by omega : left.val = 0 ∨ left.val = 1) with e | e <;> rw [e] <;> decide
    rw [h, hs]
    omega

/-- `bignum_bitsize`: the bit length, for lengths whose bits fit a 32-bit
`usize`. -/
@[step]
theorem bignum_bitsize_spec (x : Slice U64) (hx : x.length ≤ 2 ^ 25) :
    low.generic.bignum.bignum_bitsize x ⦃ r => r.val = (wordsNat x.val).size ⦄ := by
  unfold low.generic.bignum.bignum_bitsize low.generic.bignum.bignum_bitsize_loop
  apply WP.spec_bind (rind.Loop.range_loop x.length
    (fun i (d : U64) => d.val ≤ 64 * i ∧ d.val = (wordsNat (x.val.take i)).size)
    _ ?_ _ 0#u64 (by simp) (by simp) (by simp [wordsNat_nil]))
  · rintro d ⟨hd, h⟩
    rw [List.take_of_length_le (show x.val.length ≤ x.length from le_rfl)] at h
    simp only [WP.spec_ok]
    rw [← h, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by
      rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] <;> omega)
  · rintro it d he hs ⟨hd, h⟩
    simp only [low.generic.bignum.bignum_bitsize_loop.body]
    word_next it x.length hnext hlt hstep heq
    · rw [heq] at hd h; exact ⟨hd, h⟩
    · simp only [lift, bind_ok]
      have hk : (UScalar.cast .U64 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (show it.start.val < 2 ^ 64 by omega)
      step as ⟨i2, hi2⟩
      step as ⟨u, hu⟩
      step with word_bits_spec u as ⟨n, hn⟩
      step with bignum_nonzero_spec u as ⟨b, hb⟩
      step with bignum_select_spec b _ d (by rw [hb]; split <;> omega) as ⟨d', hd'⟩
      have hu' : x.val[it.start.val]!.val = u.val := by rw [hu, ← getElem!_pos]
      have hn64 : n.val ≤ 64 := by rw [hn]; exact Nat.size_le.mpr (show u.val < 2 ^ 64 from u.hBounds)
      have hhere : (core.num.U64.wrapping_add i2 n).val = 64 * it.start.val + n.val := by
        simp only [core.num.U64.wrapping_add_val_eq, UScalar.size, UScalarTy.numBits, hi2, hk]
        omega
      have hlow := wordsNat_lt' (x.val.take it.start.val)
      rw [List.length_take, Nat.min_eq_left (show it.start.val ≤ x.val.length from hs)] at hlow
      refine ⟨hnext, hstep, hlt, ?_, ?_⟩
      · rw [hd', hstep]; split
        · rw [hhere]; omega
        · omega
      · rw [hd', hstep, wordsNat_take_succ' _ _ hlt, hu']
        by_cases hz : u.val = 0
        · rw [hb, ite_eq_left hz, ite_eq_right (by decide), hz, mul_zero, add_zero]; exact h
        · rw [hb, ite_eq_right hz, ite_eq_left rfl, hhere, hn]
          have e : (wordsNat (x.val.take it.start.val) + 2 ^ (64 * it.start.val) * u.val) /
              2 ^ (64 * it.start.val) = u.val := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
          rw [size_div (n := wordsNat (x.val.take it.start.val) + 2 ^ (64 * it.start.val) * u.val)
            (h := 64 * it.start.val) (by rw [e]; exact hz), e, add_comm]

/-! ## `bignum_montifier` -/

private theorem mod_double_loop_spec (r0 : Slice U32) :
    low.generic.limb32.mont.mod_double_loop { start := 0#usize, «end» := Slice.len r0 } r0 0#u32 ⦃ r =>
      r.1.length = r0.length ∧ r.2.val ≤ 1 ∧
        words32Nat r.1.val + 2 ^ (32 * r0.length) * r.2.val = 2 * words32Nat r0.val ⦄ := by
  unfold low.generic.limb32.mont.mod_double_loop
  apply WP.spec_mono (rind.Loop.range_loop r0.length
    (fun i (s : Slice U32 × U32) => s.1.length = r0.length ∧ s.2.val ≤ 1 ∧
      s.1.val.drop i = r0.val.drop i ∧
      words32Nat (s.1.val.take i) + 2 ^ (32 * i) * s.2.val = 2 * words32Nat (r0.val.take i))
    _ ?_ _ (r0, 0#u32) (by simp) (by simp) ⟨rfl, by simp, rfl, by simp [words32Nat_nil]⟩)
  · rintro ⟨r, out⟩ ⟨hl, ho, -, h⟩
    simp only at hl ho h
    rw [List.take_of_length_le (show r.val.length ≤ r0.length from hl.le),
      List.take_of_length_le (show r0.val.length ≤ r0.length from le_rfl)] at h
    exact ⟨hl, ho, h⟩
  · rintro it ⟨r, out⟩ he hs ⟨hl, ho, hd, h⟩
    simp only at hl ho hd h
    simp only [low.generic.limb32.mont.mod_double_loop.body]
    word_next it r0.length hnext hlt hstep heq
    · rw [heq] at hd h; exact ⟨hl, ho, hd, h⟩
    · step as ⟨u, hu⟩
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = 31 := by rw [hi2]; simp
      step as ⟨next, hnx⟩
      step as ⟨i3, hi3⟩
      simp only [lift, bind_ok]
      step as ⟨r', hr'⟩
      have hu32 : u.val < 2 ^ 32 := u.hBounds
      have hu' : r0.val[it.start.val]!.val = u.val := by
        rw [← getElem!_of_drop_eq hd, hu, ← getElem!_pos]
      have hi3v : i3.val = 2 ^ 1 * (u.val % 2 ^ 31) := by
        rw [hi3, Nat.shiftLeft_eq]; simp only [u32_size]; simp; omega
      have hor : (i3 ||| out).val = 2 ^ 1 * (u.val % 2 ^ 31) + out.val := by
        rw [UScalar.val_or, hi3v, Nat.two_pow_add_eq_or_of_lt (by omega)]
      have hnv : next.val = u.val / 2 ^ 31 := by rw [hnx, Nat.shiftRight_eq_div_pow, hi2v]
      have hrL : it.start.val < r.val.length := by simp only [Slice.length] at hl hlt; omega
      have hr'v : r'.val = r.val.set it.start.val (i3 ||| out) := by rw [hr']; simp
      refine ⟨hnext, hstep, hlt, by simp [hr', hl], by rw [hnv]; omega, ?_, ?_⟩
      · rw [hstep, hr'v, drop_set_succ', ← List.drop_drop, ← List.drop_drop, hd]
      · rw [hstep, hr'v, take_set_succ' _ _ _ hrL, words32Nat_append, words32Nat_cons, words32Nat_nil,
          List.length_take, Nat.min_eq_left hrL.le, words32Nat_take_succ' _ _ hlt, hu', hor, hnv,
          show 32 * (it.start.val + 1) = 32 * it.start.val + 32 by ring, pow_add]
        have key : 2 ^ 1 * (u.val % 2 ^ 31) + 2 ^ 32 * (u.val / 2 ^ 31) = 2 * u.val := by omega
        linear_combination h + 2 ^ (32 * it.start.val) * key

/-- `mod_double`: `2r mod m`, for `r` below `m`. -/
theorem mod_double_spec (r m : Slice U32) (hl : r.length = m.length)
    (hr : words32Nat r.val < words32Nat m.val) :
    low.generic.limb32.mont.mod_double r m ⦃ r' =>
      r'.length = m.length ∧ words32Nat r'.val = 2 * words32Nat r.val % words32Nat m.val ⦄ := by
  unfold low.generic.limb32.mont.mod_double
  step with mod_double_loop_spec r as ⟨r1, out, hl1, hout, h1⟩
  step with cmp_lt_limbs_spec r1 m (by omega) as ⟨below, hbelow⟩
  have hbel : below.val ≤ 1 := by rw [hbelow]; split <;> simp
  have hbit : (out ||| (below ^^^ 1#u32)).val ≤ 1 := by rw [or_not_val _ _ hout hbel]; split <;> simp
  simp only [lift, bind_ok]
  apply WP.spec_mono (sub_limbs_masked_spec r1 m _ (neg_bit_mask _ hbit) (by omega))
  rintro r2 ⟨hl2, b, hb, h2⟩
  have hmasked : masked (core.num.U32.wrapping_sub 0#u32 (out ||| (below ^^^ 1#u32))) (words32Nat m.val) =
      if out.val = 0 ∧ below.val = 1 then 0 else words32Nat m.val := by
    unfold masked
    rw [neg_bit_val _ hbit, or_not_val _ _ hout hbel]
    by_cases hc : out.val = 0 ∧ below.val = 1 <;> simp [hc]
  rw [hmasked, hl1, hl] at h2
  rw [hl] at h1
  have b1 := words32Nat_lt' r1.val
  have b2 := words32Nat_lt' r2.val
  rw [show r1.val.length = m.length from hl1.trans hl] at b1
  rw [show r2.val.length = m.length from hl2.trans (hl1.trans hl)] at b2
  refine ⟨by omega, ?_⟩
  rw [cond_sub b1 (words32Nat_lt' m.val) b2 hout (by rw [h1]; omega)
    hb hbelow h2, h1]

/-- `r` doubled `c` times. -/
private theorem doublings_spec (m r0 : Slice U32) (c : Usize) (hl : r0.length = m.length)
    (hr : words32Nat r0.val < words32Nat m.val) :
    low.generic.limb32.mont.bignum_montifier_loop1 { start := 0#usize, «end» := c } m r0 ⦃ r =>
      r.length = m.length ∧ words32Nat r.val = 2 ^ c.val * words32Nat r0.val % words32Nat m.val ⦄ := by
  unfold low.generic.limb32.mont.bignum_montifier_loop1
  apply rind.Loop.range_loop c.val
    (fun i (r : Slice U32) => r.length = m.length ∧
      words32Nat r.val = 2 ^ i * words32Nat r0.val % words32Nat m.val)
    _ ?_ _ _ rfl (by simp) ⟨hl, by simp [Nat.mod_eq_of_lt hr]⟩
  rintro it r he hs ⟨hrl, h⟩
  simp only [low.generic.limb32.mont.bignum_montifier_loop1.body]
  word_next it c.val hnext hlt hstep heq
  · rw [heq] at h; exact ⟨hrl, h⟩
  · step with mod_double_spec r m hrl (by rw [h]; exact Nat.mod_lt _ (by omega)) as ⟨r1, hr1l, hr1⟩
    refine ⟨hnext, hstep, hlt, hr1l, ?_⟩
    rw [hr1, h, hstep, Nat.mul_mod_mod]
    congr 1; ring

/-- The top limb that is not zero, of a value that is not. -/
private theorem top_limb_spec (m : Slice U32) (hm : words32Nat m.val ≠ 0) :
    low.generic.limb32.mont.bignum_montifier_loop0 { start := 0#usize, «end» := Slice.len m } m 0#u64 ⦃ t =>
      t.val < m.length ∧ 2 ^ (32 * t.val) ≤ words32Nat m.val ⦄ := by
  have hmax : m.length < 2 ^ 64 := by
    have : m.length ≤ Usize.max := m.property
    have : Usize.max < 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
    omega
  unfold low.generic.limb32.mont.bignum_montifier_loop0
  apply WP.spec_mono (rind.Loop.range_loop m.length
    (fun i (t : U64) => words32Nat (m.val.take i) = 0 ∨
      t.val < i ∧ 2 ^ (32 * t.val) ≤ words32Nat (m.val.take i))
    _ ?_ _ 0#u64 (by simp) (by simp) (.inl (by simp [words32Nat_nil])))
  · intro t h
    rw [List.take_of_length_le (show m.val.length ≤ m.length from le_rfl)] at h
    exact h.resolve_left hm
  · rintro it t he hs h
    simp only [low.generic.limb32.mont.bignum_montifier_loop0.body]
    word_next it m.length hnext hlt hstep heq
    · rw [heq] at h; exact h
    · step as ⟨u, hu⟩
      simp only [lift, bind_ok]
      step with bignum_nonzero_spec _ as ⟨b, hb⟩
      rw [from_wide_val] at hb
      step with bignum_select_spec b _ t (by rw [hb]; split <;> omega) as ⟨t', ht'⟩
      have hu' : m.val[it.start.val]!.val = u.val := by rw [hu, ← getElem!_pos]
      have hk : (UScalar.cast .U64 it.start).val = it.start.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (show it.start.val < 2 ^ 64 by omega)
      refine ⟨hnext, hstep, hlt, ?_⟩
      rw [hstep, words32Nat_take_succ' _ _ hlt, hu', ht']
      by_cases hz : u.val = 0
      · rw [hb, ite_eq_left hz, ite_eq_right (by decide), hz, mul_zero, add_zero]
        rcases h with h | ⟨h1, h2⟩
        · exact .inl h
        · exact .inr ⟨by omega, h2⟩
      · rw [hb, ite_eq_right hz, ite_eq_left rfl, hk]
        exact .inr ⟨by omega, le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_left _ _)⟩

private theorem usize_ilog2_spec (x : Usize) (hx : x.val ≠ 0) :
    core.num.Usize.ilog2 x ⦃ r => r.val = x.val.log2 ⦄ := by
  unfold core.num.Usize.ilog2
  rw [dite_eq_right_of_eq_false (eq_false hx)]
  simp [WP.spec_ok, UScalar.ofNatCore_val_eq]

/-- Squaring `2^a` in Montgomery form gives `2^(2a)` in it. -/
private theorem mont_square_pow {M K a R R' : Nat} (hc : Nat.Coprime K M) (hR : R = 2 ^ a * K % M)
    (hlt : R' < M) (h : R' * K % M = R * R % M) : R' = 2 ^ (2 * a) * K % M := by
  rw [← Nat.mod_eq_of_lt hlt]
  apply Nat.ModEq.cancel_right_of_coprime (c := K) hc.symm
  calc R' * K ≡ R * R [MOD M] := h
    _ ≡ (2 ^ a * K) * (2 ^ a * K) [MOD M] := by
      rw [hR]; exact (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
    _ = 2 ^ (2 * a) * K * K := by rw [two_mul, pow_add]; ring

/-- The squarings and doublings by the bits of `e` below its top one. -/
private theorem montifier_powers_spec (m r0 : Slice U32) (n e : Usize) (n0 : U32) (sq0 : Std.Array U32 512#usize)
    (hn : n.val = m.length) (hk1 : 1 ≤ m.length) (hk : m.length ≤ 256)
    (hodd : words32Nat m.val % 2 = 1) (hn0 : (words32Nat m.val * n0.val + 1) % 2 ^ 32 = 0)
    (hl : r0.length = m.length)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (hs : iter.iter.start.val = 0)
    (hend : iter.iter.end.val < 32)
    (hr : words32Nat r0.val = 2 ^ (e.val / 2 ^ iter.iter.end.val) * 2 ^ (32 * m.length) % words32Nat m.val) :
    low.generic.limb32.mont.bignum_montifier_loop2 iter m n n0 r0 e sq0 ⦃ r =>
      r.length = m.length ∧ words32Nat r.val = 2 ^ e.val * 2 ^ (32 * m.length) % words32Nat m.val ⦄ := by
  have hc : Nat.Coprime (2 ^ (32 * m.length)) (words32Nat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))
  unfold low.generic.limb32.mont.bignum_montifier_loop2
  apply loop.spec_decr_nat (fun x => x.1.iter.end.val)
    (fun x : core.iter.adapters.rev.Rev (core.ops.range.Range U32) × Slice U32 × Std.Array U32 512#usize =>
      x.1.iter.start.val = 0 ∧ x.1.iter.end.val < 32 ∧ x.2.1.length = m.length ∧
      words32Nat x.2.1.val = 2 ^ (e.val / 2 ^ x.1.iter.end.val) * 2 ^ (32 * m.length) % words32Nat m.val)
  · rintro ⟨it, r, sq⟩ ⟨hs, he, hrl, hr⟩
    simp only at hs he hrl hr
    simp only [low.generic.limb32.mont.bignum_montifier_loop2.body]
    step as ⟨o, iter1, hst, ho⟩
    cases o with
    | none =>
      have h0 : it.iter.end.val = 0 := by
        split at ho
        · simp at ho
        · omega
      rw [h0, pow_zero, Nat.div_one] at hr
      simp only [WP.spec_ok]
      exact ⟨hrl, hr⟩
    | some bit =>
      have hlt : it.iter.start.val < it.iter.end.val := by
        by_contra hc; simp [hc] at ho
      simp only [hlt, ↓reduceIte, Option.some.injEq] at ho
      obtain ⟨hbit, hj⟩ := ho
      have hrlt : words32Nat r.val < words32Nat m.val := by rw [hr]; exact Nat.mod_lt _ (by omega)
      step as ⟨i, hi⟩
      step as ⟨s, back, hsv, hsl, hback⟩
      step with mont_sqr_limbs_spec s r m n0 hk1 hk hrl (by omega) hrlt hn0 as ⟨s1, hs1l, hs1lt, hs1⟩
      step as ⟨s2, hs2, hs2l⟩
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 r s2 (by omega) as ⟨r1, hr1⟩
      subst r1
      have hs2v : s2.val = s1.val.drop m.length := by
        have hs1L : s1.val.length = 2 * m.length := hs1l
        have hsqL : sq.val.length = 512 := sq.property
        have hmL : m.val.length = m.length := rfl
        rw [hs2, Array.val_to_slice, hback, hi, hn, List.slice, setSlice_eq _ _ _ (by omega)]
        simp only [List.take_zero, List.nil_append, zero_add]
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega),
          List.take_of_length_le (by simp; omega)]
      rw [← hs2v] at hs1lt hs1
      have hsq := mont_square_pow hc hr hs1lt hs1
      have hs2L : s2.length = m.length := by omega
      step as ⟨i1, hi1⟩
      case hy =>
        have : bit.val < 32 := by rw [hbit]; omega
        rcases System.Platform.numBits_eq with h' | h' <;> simp [h'] <;> omega
      simp only [lift, bind_ok]
      have hdiv : e.val / 2 ^ iter1.iter.end.val = 2 * (e.val / 2 ^ it.iter.end.val) + i1.val % 2 := by
        rw [hi1, Nat.shiftRight_eq_div_pow, hbit, ← hj, pow_succ, ← Nat.div_div_eq_div_mul]; omega
      have hand : (i1 &&& 1#usize = 1#usize) ↔ i1.val % 2 = 1 := by
        rw [UScalar.eq_equiv, UScalar.val_and]; simp [Nat.and_one_is_mod]
      split
      · rename_i h
        rw [hand] at h
        step with mod_double_spec s2 m hs2L hs1lt as ⟨r2, hr2l, hr2⟩
        refine ⟨by rw [hst]; exact hs, by omega, hr2l, ?_, by omega⟩
        rw [hr2, hsq, hdiv, h, Nat.mul_mod_mod, pow_succ]
        congr 1; ring
      · rename_i h
        rw [hand] at h
        simp only [WP.spec_ok]
        refine ⟨by rw [hst]; exact hs, by omega, hs2L, ?_, by omega⟩
        rw [hsq, hdiv, show i1.val % 2 = 0 by omega, add_zero]
  · exact ⟨hs, hend, hl, hr⟩

/-- `bignum_montifier`: `2^(128k) mod m`, for an odd `m` above one of at most
`MAX_WORDS` words. -/
theorem bignum_montifier_spec (z m t : Slice U64) (hm : m.length = z.length) (hk : m.length ≤ 128)
    (hodd : wordsNat m.val % 2 = 1) (h1 : 1 < wordsNat m.val) :
    low.generic.limb32.mont.bignum_montifier z m t ⦃ r =>
      r.1.length = z.length ∧ wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val ⦄ := by
  unfold low.generic.limb32.mont.bignum_montifier
  have hmL : m.val.length = m.length := rfl
  have hm0 : 1 ≤ m.length := by
    by_contra h
    have hlt := wordsNat_lt' m.val
    rw [hmL, show m.length = 0 by omega] at hlt
    omega
  simp only [lift, bind_ok, limb_bits]
  step with limbs_spec m (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨m1, _, hm1l, hm1v⟩
  step as ⟨l0, hl0⟩
  have hl0v : l0.val = wordsNat m.val % 2 ^ 32 := by
    rw [← hm1v, words32Nat_mod_limb _ (by simp only [Slice.length] at hm1l; omega), hl0, ← getElem!_pos]
  step with neg_inverse_spec l0 (by rw [hl0v, Nat.mod_mod_of_dvd _ (by norm_num)]; exact hodd) as ⟨n0, hn0⟩
  have hn0' : (words32Nat m1.val * n0.val + 1) % 2 ^ 32 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hm1v, ← hl0v, Nat.mod_eq_of_lt (show n0.val < 2 ^ 32 from n0.hBounds), ← Nat.add_mod]
    exact hn0
  step with top_limb_spec m1 (by omega) as ⟨top, htl, htop⟩
  simp only [low.ct.into_public, bind_ok]
  have htc : (UScalar.cast .Usize top).val = top.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by
      rcases System.Platform.numBits_eq with h' | h' <;> simp [UScalarTy.numBits, h'] <;> omega)
  step as ⟨r, back, hr, hrl, _⟩
  have hrL : r.length = m1.length := by simpa using hrl
  step as ⟨s, hs⟩
  have hsl : s.length = m1.length := by simp [hs, hrL]
  have hsv : words32Nat s.val = 2 ^ (32 * top.val) := by
    have hrz : r.val = List.replicate m1.length 0#u32 := by
      have : m1.val.length ≤ 256 := by simp only [Slice.length] at hm1l hk; omega
      have hm1L : m1.val.length = m1.length := rfl
      rw [hr, Array.repeat_val, List.slice, List.drop_zero, List.take_replicate]
      congr 1
      simp only [Nat.sub_zero]
      have : (256#usize).val = 256 := rfl
      omega
    have h := words32Nat_set r.val top.val 1#u32 (lt_of_lt_of_eq htl hrL.symm)
    rw [hrz, words32Nat_replicate_zero, getElem!_pos _ _ (by simp; omega)] at h
    rw [hs, Slice.set_val_eq, htc, hrz]
    simpa using h
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hi5v : i5.val = 32 * (m1.length - top.val) + 1 := by
    rw [hi5, hi4, hi3, htc]; simp
  have hslt : words32Nat s.val < words32Nat m1.val := by
    rw [hsv]
    refine lt_of_le_of_ne htop fun h => ?_
    rcases Nat.eq_zero_or_pos top.val with h0 | h0
    · rw [h0] at h; omega
    · rw [hm1v] at h
      have : 2 ∣ wordsNat m.val := by rw [← h]; exact dvd_pow_self 2 (by omega)
      omega
  step with doublings_spec m1 s i5 hsl hslt as ⟨r2, hr2l, hr2⟩
  step as ⟨e, he⟩
  have hev : e.val = 32 * m1.length := by rw [he]; simp
  step with usize_ilog2_spec e (by omega) as ⟨L, hL⟩
  have hL32 : L.val < 32 := by
    rw [hL]
    exact (Nat.log2_lt (by omega)).mpr (by omega)
  step as ⟨iter, hiter⟩
  step with montifier_powers_spec m1 r2 (Slice.len m1) e n0 (Array.repeat 512#usize 0#u32) (by simp) (by omega)
    (by omega) (by rw [hm1v]; exact hodd) hn0' hr2l iter (by rw [hiter]; rfl) (by rw [hiter]; exact hL32)
    (by
      rw [hiter]
      simp only
      rw [hL, div_pow_log2 _ (by omega), hr2, hsv, hi5v, pow_one, ← pow_add, ← pow_succ']
      congr 2; omega) as ⟨r3, hr3l, hr3⟩
  step with join_spec r3 z (by omega) as ⟨z1, hz1l, hz1⟩
  refine ⟨hz1l, ?_⟩
  rw [hz1, List.take_of_length_le (show r3.val.length ≤ 2 * z.length from by
    simp only [Slice.length] at hr3l hm1l hm ⊢; omega), hr3, hm1v, hev, ← pow_add]
  congr 2; omega

end rind.armv7
