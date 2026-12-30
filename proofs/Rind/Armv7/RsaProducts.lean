module
public import Rind.Armv7.RsaWords
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa rind.armv7.limb32

/-!
# The CRT's product and Montgomery reduction on armv7

`low::generic::mont`'s `bignum_mul` and `bignum_montredc`, which split 64-bit
words into 32-bit limbs, at the widths `MAX_WORDS` allows.
-/

namespace rind.armv7

/-! ## `bignum_mul` -/

private theorem replicate_zero (n j : Nat) : (List.replicate n 0#u32)[j]!.val = 0 := by
  rcases Nat.lt_or_ge j n with h | h
  · rw [getElem!_pos _ _ (by rwa [List.length_replicate]), List.getElem_replicate]; rfl
  · rw [getElem!_neg _ _ (by rw [List.length_replicate]; omega)]; rfl

private theorem mul_loop_spec (x y : Slice U32) (n : Usize) (hn : y.length = n.val)
    (hx : x.length ≤ 256) (hy : y.length ≤ 256) :
    low.generic.limb32.mont.bignum_mul_loop { start := 0#usize, «end» := Slice.len x } x y n
      (Array.repeat 512#usize 0#u32) ⦃ r => words32Nat r.val = words32Nat x.val * words32Nat y.val ⦄ := by
  have hinit : words32Nat (Array.repeat 512#usize 0#u32).val = words32Nat (x.val.take 0) * words32Nat y.val ∧
      ∀ j, 0 + n.val ≤ j → (Array.repeat 512#usize 0#u32).val[j]!.val = 0 := by
    constructor
    · rw [Array.repeat_val, words32Nat_replicate_zero, List.take_zero, words32Nat_nil, zero_mul]
    · intro j _
      rw [Array.repeat_val]
      exact replicate_zero _ j
  unfold low.generic.limb32.mont.bignum_mul_loop
  apply WP.spec_mono (rind.Loop.range_loop x.length
    (fun i (a : Array U32 512#usize) => words32Nat a.val = words32Nat (x.val.take i) * words32Nat y.val ∧
      ∀ j, i + n.val ≤ j → a.val[j]!.val = 0)
    _ ?_ _ _ (by simp) (by simp) hinit)
  · rintro r ⟨h, -⟩
    rwa [List.take_of_length_le (show x.val.length ≤ x.length from le_rfl)] at h
  · rintro it a he hs ⟨h, hz⟩
    simp only [low.generic.limb32.mont.bignum_mul_loop.body]
    have haL : a.val.length = 512 := a.property
    word_next it x.length hnext hlt hstep heq
    · rw [heq] at h hz; exact ⟨h, hz⟩
    · step as ⟨i1, hi1⟩
      step as ⟨s, back, hs, hsl, hback⟩
      have hsl' : s.length = n.val := by omega
      step as ⟨u, hu⟩
      step with mul_add_spec s y u (by omega) as ⟨c, s1, hs1l, hc, hs1⟩
      step as ⟨c1, hc1⟩
      step as ⟨b, hb⟩
      have hc1v : c1.val = c.val := by
        rw [hc1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hc
      have hs1L : s1.val.length = n.val := by simp only [Slice.length] at hs1l hsl'; omega
      have hbk : (back s1).val = a.val.setSlice! it.start.val s1.val := by rw [hback]
      have hw := words32Nat_window a.val s1.val it.start.val (by omega)
      rw [hs1L, ← hi1, show a.val.slice it.start.val i1.val = s.val from hs.symm, ← hbk] at hw
      have hset := words32Nat_set (back s1).val i1.val c1 (by rw [hbk, List.length_setSlice!]; omega)
      have hgone : ∀ j, it.start.val + n.val ≤ j → (back s1).val[j]!.val = 0 := by
        intro j hj
        rw [hbk, List.getElem!_setSlice!_same _ _ _ _ (Or.inr (by omega))]
        exact hz j hj
      rw [hgone i1.val hi1.ge, mul_zero, add_zero, hc1v] at hset
      have hbv : b.val = (back s1).val.set i1.val c1 := by rw [hb]; simp
      have hu' : x.val[it.start.val]!.val = u.val := by rw [hu, ← getElem!_pos]
      refine ⟨hnext, hstep, hlt, ?_, fun j hj => ?_⟩
      · rw [hbv, hset, hstep, words32Nat_take_succ' _ _ hlt, hu', hi1,
          show 32 * (it.start.val + n.val) = 32 * it.start.val + 32 * n.val by ring, pow_add]
        rw [hsl'] at hs1
        have e : words32Nat (back s1).val + 2 ^ (32 * it.start.val) * words32Nat s.val =
            words32Nat (x.val.take it.start.val) * words32Nat y.val +
              2 ^ (32 * it.start.val) * words32Nat s1.val := by rw [hw, h]
        zify at e hs1 ⊢
        linear_combination e + 2 ^ (32 * it.start.val) * hs1
      · rw [hbv, getElem!_set_ne' _ _ _ _ (by omega)]
        exact hgone j (by omega)

/-- `bignum_mul`: the product, zero above it, for factors `MAX_WORDS` allows
and an output its limb buffer covers. -/
@[step]
theorem bignum_mul_spec (z x y : Slice U64) (_hz : x.length + y.length ≤ z.length)
    (hx : x.length ≤ 128) (hy : y.length ≤ 128) (hz2 : z.length ≤ 256) :
    low.generic.limb32.mont.bignum_mul z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ := by
  unfold low.generic.limb32.mont.bignum_mul
  simp only [lift, bind_ok]
  have hxL : x.val.length = x.length := rfl
  have hyL : y.val.length = y.length := rfl
  step with limbs_spec x (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨x1, _, hx1l, hx1⟩
  step with limbs_spec y (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨y1, _, hy1l, hy1⟩
  step with mul_loop_spec x1 y1 (Slice.len y1) (by simp) (by omega) (by omega) as ⟨a, ha⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU64 z 0#u64 (by simp [WP.spec_ok]) as ⟨z1, hz1l, _⟩
  have haL : a.to_slice.length = 512 := by simp only [Slice.length, Array.val_to_slice]; exact a.property
  step with join_spec a.to_slice z1 (by omega) as ⟨r, hrl, hr⟩
  refine ⟨by omega, ?_⟩
  rw [hr, Array.val_to_slice, words32Nat_take_mod, ha, hx1, hy1, hz1l,
    show 32 * (2 * z.length) = 64 * z.length by ring]

/-! ## `bignum_montredc` -/

private theorem per_word_eq : low.generic.limb32.mont.PER_WORD = ok 2#usize := by
  unfold low.generic.limb32.mont.PER_WORD
  rw [show core.num.U64.BITS / core.num.U32.BITS = ok 2#u32 from rfl, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

theorem limb_bits : UScalar.cast .Usize core.num.U32.BITS = 32#usize := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, show core.num.U32.BITS = 32#u32 from rfl]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

/-- A word of `l`, zero past its end, as a digit of its value. -/
private theorem word_digit (l : List U64) (q : Nat) :
    (if q < l.length then l[q]!.val else 0) = wordsNat l / 2 ^ (64 * q) % 2 ^ 64 := by
  split
  · rename_i h
    rw [wordsNat_div_word l q h, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show (l[q]).val < 2 ^ 64 from (l[q]).hBounds), getElem!_pos l q h]
  · rename_i h
    rw [Nat.div_eq_of_lt, Nat.zero_mod]
    exact lt_of_lt_of_le (wordsNat_lt' l) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Limb `i` of a value, from the word that holds it. -/
private theorem limb_digit (X i : Nat) :
    X / 2 ^ (64 * (i / 2)) % 2 ^ 64 / 2 ^ (32 * (i % 2)) % 2 ^ 32 = X / 2 ^ (32 * i) % 2 ^ 32 := by
  rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;> rw [h]
  · rw [mul_zero, pow_zero, Nat.div_one, Nat.mod_mod_of_dvd _ (by norm_num),
      show 64 * (i / 2) = 32 * i by omega]
  · rw [mul_one, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod,
      Nat.div_div_eq_div_mul, ← pow_add, show 64 * (i / 2) + 32 = 32 * i by omega]

private theorem redc_input_spec (x : Slice U64) (t0 : Slice U32) :
    low.generic.limb32.mont.bignum_montredc_loop 2#usize { start := 0#usize, «end» := Slice.len t0 } x t0 ⦃ r =>
      r.length = t0.length ∧ words32Nat r.val = wordsNat x.val % 2 ^ (32 * t0.length) ⦄ := by
  unfold low.generic.limb32.mont.bignum_montredc_loop
  apply WP.spec_mono (rind.Loop.range_loop t0.length
    (fun i (t : Slice U32) => t.length = t0.length ∧
      words32Nat (t.val.take i) = wordsNat x.val % 2 ^ (32 * i))
    _ ?_ _ t0 (by simp) (by simp) ⟨rfl, by simp [words32Nat_nil, Nat.mod_one]⟩)
  · rintro r ⟨hl, h⟩
    rw [List.take_of_length_le (show r.val.length ≤ t0.length from hl.le)] at h
    exact ⟨hl, h⟩
  · rintro it t he hs ⟨hl, h⟩
    simp only [low.generic.limb32.mont.bignum_montredc_loop.body, limb_bits]
    word_next it t0.length hnext hlt hstep heq
    · rw [heq] at h; exact ⟨hl, h⟩
    · step as ⟨q, hq⟩
      step as ⟨w, hw⟩
      simp only [lift, bind_ok]
      step as ⟨b, hb⟩
      have hb2 : b.val < 2 := by rw [hb]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨sh, hsh⟩
      step as ⟨v, hv, _⟩
      step as ⟨t', ht'⟩
      have hvv : (UScalar.cast .U32 v).val = wordsNat x.val / 2 ^ (32 * it.start.val) % 2 ^ 32 := by
        rw [UScalar.cast_val_eq, hv, Nat.shiftRight_eq_div_pow, hw, show x.length = x.val.length from rfl, word_digit,
          hq, hsh, hb]
        exact limb_digit _ _
      refine ⟨hnext, hstep, hlt, by simp [ht', hl], ?_⟩
      have htL : it.start.val < t.val.length := by simp only [Slice.length] at hl hlt; omega
      rw [hstep, ht', Slice.set_val_eq, take_set_succ' _ _ _ htL, words32Nat_append, words32Nat_cons,
        words32Nat_nil, List.length_take, Nat.min_eq_left htL.le, h, hvv, mul_zero, add_zero,
        show 32 * (it.start.val + 1) = 32 * it.start.val + 32 by ring, pow_add, Nat.mod_mul]

/-- Newton's step on a 32-bit limb, as `newton_step` on a word. -/
private theorem newton_step32 (x a k : Nat) (h : (2 : Int) ^ k ∣ (x : Int) * a - 1) :
    (2 : Int) ^ min (2 * k) 32 ∣
      (x : Int) * ((a * ((2 + (2 ^ 32 - x * a % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 : Nat) : Int) - 1 := by
  have hle : x * a % 4294967296 ≤ 4294967296 := (Nat.mod_lt _ (by norm_num)).le
  push_cast [Nat.cast_sub hle]
  rw [show (4294967296 : Int) = 2 ^ 32 by norm_num]
  have h0 : (2 : Int) ^ 32 ≡ 0 [ZMOD 2 ^ 32] := by simp [Int.ModEq]
  have h1 : ((2 : Int) + (2 ^ 32 - (x : Int) * a % 2 ^ 32)) % 2 ^ 32 ≡ 2 - x * a [ZMOD 2 ^ 32] := by
    refine (Int.mod_modEq _ _).trans ?_
    calc (2 : Int) + (2 ^ 32 - (x : Int) * a % 2 ^ 32) ≡ 2 + (0 - x * a) [ZMOD 2 ^ 32] :=
          (h0.sub (Int.mod_modEq _ _)).add_left 2
      _ = 2 - x * a := by ring
  have h2 : (x : Int) * ((a : Int) * (((2 : Int) + (2 ^ 32 - (x : Int) * a % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32) - 1 ≡
      -(((x : Int) * a - 1) ^ 2) [ZMOD 2 ^ 32] := by
    calc _ ≡ (x : Int) * (a * (2 - x * a)) - 1 [ZMOD 2 ^ 32] :=
          (((Int.mod_modEq _ _).trans (h1.mul_left _)).mul_left _).sub_right 1
      _ = _ := by ring
  have hd1 : (2 : Int) ^ min (2 * k) 32 ∣ 2 ^ 32 := pow_dvd_pow 2 (min_le_right _ _)
  have hd2 : (2 : Int) ^ min (2 * k) 32 ∣ ((x : Int) * a - 1) ^ 2 :=
    (pow_dvd_pow 2 (min_le_left _ _)).trans (by rw [pow_mul']; exact pow_dvd_pow_of_dvd h 2)
  have := dvd_sub (hd1.trans (Int.ModEq.dvd h2.symm)) hd2
  rwa [sub_neg_eq_add, add_sub_cancel_right] at this

private theorem newton_start32 (x : Nat) (hx : x % 2 = 1) :
    (32 : Int) ∣ (x : Int) * (((x * 3 % 2 ^ 32) ^^^ 2 : Nat) : Int) - 1 := by
  have e := xor_mod_pow (x * 3 % 2 ^ 32) 2 5
  rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 5 ∣ 2 ^ 32), show (2 : Nat) ^ 5 = 32 from rfl] at e
  have : x * ((x * 3 % 2 ^ 32) ^^^ 2) % 32 = 1 := by
    rw [Nat.mul_mod, e, Nat.mul_mod x 3]
    have hr : x % 32 < 32 := Nat.mod_lt _ (by norm_num)
    have hodd : x % 32 % 2 = 1 := by omega
    generalize x % 32 = r at hr hodd
    revert r; decide
  have h' : ((x : Int) * (((x * 3 % 2 ^ 32) ^^^ 2 : Nat) : Int)) % 32 = 1 := by exact_mod_cast this
  exact Int.ModEq.dvd (show (1 : Int) % 32 = _ % 32 by rw [h']; rfl)

/-- `neg_inverse`: `-m⁻¹` modulo a limb. -/
theorem neg_inverse_spec (m : U32) (hodd : m.val % 2 = 1) :
    low.generic.limb32.mont.neg_inverse m ⦃ r => (m.val * r.val + 1) % 2 ^ 32 = 0 ⦄ := by
  have hsz : UScalar.size UScalarTy.U32 = 2 ^ 32 := by simp [limb32.u32_size]
  unfold low.generic.limb32.mont.neg_inverse low.generic.limb32.mont.neg_inverse_loop
  simp only [lift, bind_ok]
  rw [show low.generic.limb32.mont.NEWTON_STEPS = 3#usize by
    unfold low.generic.limb32.mont.NEWTON_STEPS; rfl]
  apply WP.spec_bind (rind.Loop.range_loop 3
    (fun i (a : U32) => (2 : Int) ^ min (5 * 2 ^ i) 32 ∣ (m.val : Int) * a.val - 1)
    _ ?_ _ _ rfl (by simp) ?_)
  · intro a ha
    simp only [lift, bind_ok, u32_zero_sub]
    simp only [WP.spec_ok]
    have hlt : a.val < 2 ^ 32 := a.hBounds
    show (m.val * (-a.bv : BitVec 32).toNat + 1) % 2 ^ 32 = 0
    rw [show (-a.bv : BitVec 32).toNat = (2 ^ 32 - a.val) % 2 ^ 32 from BitVec.toNat_neg _]
    apply Nat.mod_eq_zero_of_dvd
    have h0 : (2 : Int) ^ 32 ≡ 0 [ZMOD 2 ^ 32] := by simp [Int.ModEq]
    have h1 : (m.val : Int) * (((2 : Int) ^ 32 - a.val) % 2 ^ 32) + 1 ≡ -((m.val : Int) * a.val - 1)
        [ZMOD 2 ^ 32] := by
      calc _ ≡ (m.val : Int) * (0 - a.val) + 1 [ZMOD 2 ^ 32] :=
            (((Int.mod_modEq _ _).trans (h0.sub_right _)).mul_left _).add_right 1
        _ = _ := by ring
    have h2 := dvd_add (Int.ModEq.dvd h1.symm) (dvd_neg.mpr (by simpa using ha))
    rw [sub_add_cancel] at h2
    have e : ((m.val * ((2 ^ 32 - a.val) % 2 ^ 32) + 1 : Nat) : Int) =
        (m.val : Int) * (((2 : Int) ^ 32 - a.val) % 2 ^ 32) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Int.natCast_mod, Nat.cast_sub hlt.le]; push_cast; rfl
    rw [← e] at h2
    exact_mod_cast h2
  · rintro it a he hs h
    simp only [low.generic.limb32.mont.neg_inverse_loop.body]
    word_next it 3 hnext hlt hstep heq
    · rw [heq] at h; exact h
    · simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨hnext, hstep, hlt, ?_⟩
      have hn := newton_step32 m.val a.val _ h
      rw [hstep, show min (5 * 2 ^ (it.start.val + 1)) 32 = min (2 * min (5 * 2 ^ it.start.val) 32) 32 by
        rw [pow_succ]; omega]
      simpa [core.num.U32.wrapping_mul_val_eq, core.num.U32.wrapping_sub_val_eq, hsz] using hn
  · have h := newton_start32 m.val hodd
    simpa [UScalar.val_xor, core.num.U32.wrapping_mul_val_eq, hsz] using h

/-- `bignum_montredc`: `x·2^(-64p)` modulo the odd `m`, for `x`'s low words
below `2^(64p)·m`, at widths `MAX_WORDS` allows. -/
theorem bignum_montredc_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hm1 : 1 ≤ m.length) (hm128 : m.length ≤ 128) (hp : p.val ≤ 128)
    (hodd : wordsNat m.val % 2 = 1)
    (hx : wordsNat x.val % 2 ^ (64 * (z.length + p.val)) < 2 ^ (64 * p.val) * wordsNat m.val) :
    low.generic.limb32.mont.bignum_montredc z x m p ⦃ r =>
      r.length = z.length ∧
        ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
          wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val ⦄ := by
  unfold low.generic.limb32.mont.bignum_montredc
  simp only [per_word_eq, lift, bind_ok]
  have hmL : m.val.length = m.length := rfl
  step with limbs_spec m (Array.repeat 256#usize 0#u32) (by simp; omega) as ⟨m1, _, hm1l, hm1v⟩
  have hp0 : (UScalar.cast .Usize p).val = p.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega)
  step as ⟨p1, hp1⟩
  step as ⟨i3, hi3⟩
  step as ⟨t, back, ht, htl, _⟩
  have hi3v : i3.val = 2 * p.val + 2 * m.length := by rw [hi3, hp1, hp0]; simp [hm1l]; ring
  have htl' : t.length = 2 * p.val + 2 * m.length := by rw [htl, hi3v]
  step with redc_input_spec x t as ⟨t2, ht2l, ht2⟩
  step as ⟨m0, hm0⟩
  have hm0v : m0.val = wordsNat m.val % 2 ^ 32 := by
    rw [← hm1v, words32Nat_mod_limb _ (by simp only [Slice.length] at hm1l; omega), hm0, ← getElem!_pos]
  step with neg_inverse_spec m0 (by rw [hm0v, Nat.mod_mod_of_dvd _ (by norm_num)]; exact hodd) as ⟨n0, hn0⟩
  have hn0' : (words32Nat m1.val * n0.val + 1) % 2 ^ 32 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, hm1v, ← hm0v, Nat.mod_eq_of_lt (show n0.val < 2 ^ 32 from n0.hBounds), ← Nat.add_mod]
    exact hn0
  have hpow : 32 * t.length = 64 * (z.length + p.val) := by rw [htl', hm]; ring
  rw [hpow] at ht2
  have hsub : t2.length - m1.length = 2 * p.val := by omega
  have hp64 : 32 * (2 * p.val) = 64 * p.val := by ring
  step with redc_spec t2 m1 n0 (by omega) (by omega) hn0' (by rw [ht2, hsub, hp64, hm1v]; exact hx)
    as ⟨t3, ht3l, hlt, hmod⟩
  rw [hsub] at hlt hmod
  rw [hp64, ht2, hm1v] at hmod
  rw [hm1v] at hlt
  step as ⟨s, hs, hsl⟩
  have hp1v : p1.val = 2 * p.val := by rw [hp1, hp0]; exact mul_comm _ _
  rw [hp1v] at hs hsl
  have hsl' : s.length = 2 * z.length := by omega
  step with join_spec s z (by omega) as ⟨r, hrl, hr⟩
  rw [List.take_of_length_le (show s.val.length ≤ 2 * z.length from hsl'.le), hs] at hr
  refine ⟨hrl, fun i hi => ?_⟩
  rw [← hr] at hlt hmod
  rw [← Nat.mod_eq_of_lt hlt]
  have h1 : wordsNat r.val * (2 ^ (64 * p.val) * i) ≡ wordsNat r.val * 1 [MOD wordsNat m.val] :=
    Nat.ModEq.mul_left _ hi
  have h2 : wordsNat r.val * 2 ^ (64 * p.val) * i ≡
      wordsNat x.val % 2 ^ (64 * (z.length + p.val)) * i [MOD wordsNat m.val] := Nat.ModEq.mul_right _ hmod
  rw [mul_one, ← mul_assoc] at h1
  rw [mul_comm i]
  exact h1.symm.trans h2

end rind.armv7
