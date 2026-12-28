module
public import Rind.Portable.Curve25519.FiatScalar
public import Rind.Portable.Curve25519.Point
public import Rind.Ed25519Decode
public import Rind.RsaLemmas
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s point decoding

`edwards25519_decode` is RFC 8032 section 5.1.3's decoding: it accepts exactly
the encodings of the group's points and returns their affine coordinates.
-/

namespace rind.portable.edwards
open rind.portable.low.portable.curve25519 rind.portable.edwards.low.portable.curve25519

theorem words_eq_iff (a b : Std.Array U64 4#usize) : a.val = b.val ↔ wordsNat a.val = wordsNat b.val :=
  ⟨fun h => h ▸ rfl, fun h => rsa.wordsNat_inj _ _ (by rw [a.property, b.property]) h⟩

@[step]
theorem words_eq_spec (a b : Std.Array U64 4#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b
      ⦃ r => r = true ↔ wordsNat a.val = wordsNat b.val ⦄ := by
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [this]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [Slice.eq_iff, Array.val_to_slice, Array.val_to_slice, words_eq_iff] at hr
  exact hr

@[step]
theorem words_ne_spec (a b : Std.Array U64 4#usize) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b
      ⦃ r => r = true ↔ wordsNat a.val ≠ wordsNat b.val ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  step as ⟨b, hb⟩
  simp [hb]

@[step]
theorem pow_p58_spec (x : Fe) (hx : Tight x) :
    pow_p58 x ⦃ r => Tight r ∧ fe r = fe x ^ ((p25519 - 5) / 8) ⦄ := by
  unfold pow_p58
  step as ⟨e250, x11, h250, k250, h11, k11⟩
  step as ⟨t, _, h⟩
  step as ⟨r, hr, e⟩
  refine ⟨hr, ?_⟩
  rw [e, h, k250, ← pow_mul, ← pow_succ]
  rfl

theorem d_tight : Tight tables.D := by
  unfold tables.D Tight
  decide +kernel

theorem fe_d : fe tables.D = dF := by
  unfold tables.D
  decide +kernel

theorem sqrt_m1_tight : Tight tables.SQRT_M1 := by
  unfold tables.SQRT_M1 Tight
  decide +kernel

theorem fe_sqrt_m1 : fe tables.SQRT_M1 ^ 2 = -1 := by
  unfold tables.SQRT_M1
  decide +kernel

/-- The words of a point: x's and then y's. -/
theorem store_spec (res : Std.Array U64 8#usize) (x y : Std.Array U64 4#usize) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) res { «end» := 4#usize }
      let s1 ← lift (Array.to_slice x)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
      let res1 := index_mut_back s2
      let (s3, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) res1 { start := 4#usize }
      let s4 ← lift (Array.to_slice y)
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
      let res2 := index_mut_back1 s5
      ok (true, res2)) ⦃ r => r.1 = true ∧ r.2.val = x.val ++ y.val ⦄ := by
  have hr : res.val.length = 8 := res.property
  have hx : x.val.length = 4 := x.property
  have hy : y.val.length = 4 := y.property
  step*
  have h1 : (index_mut_back s2).val = x.val ++ res.val.drop 4 := by
    rw [s_post2, s2_post, s1_post, Array.val_to_slice]
    have := setSlice!_append [] (res.val.take 4) (res.val.drop 4) x.val (by simp [hr, hx])
    simpa using this
  rw [s3_post2, h1, s5_post, s4_post, Array.val_to_slice]
  have := setSlice!_append x.val (res.val.drop 4) [] y.val (by simp [hr, hy])
  simpa [hx] using this

theorem pairNat_words {l : List U64} {x y : Std.Array U64 4#usize} (h : l = x.val ++ y.val) :
    pairNat l = (wordsNat x.val, wordsNat y.val) := by
  have hx : x.val.length = 4 := x.property
  have hy : y.val.length = 4 := y.property
  rw [h, pairNat, List.take_left' hx, List.drop_left' hx, List.take_of_length_le hy.le]

/-- The end of decoding, which the translation repeats per branch: the root of
the encoded parity, and y. -/
def finish (x : Fe) (xw y : Std.Array U64 4#usize) (sign : U64) (res : Std.Array U64 8#usize) :
    Result (Bool × Std.Array U64 8#usize) := do
  let i3 ← Array.index_usize xw 0#usize
  let i4 ← lift (i3 &&& 1#u64)
  let xw1 ←
    if i4 != sign
    then
      do
      let f2tfe7 ← neg x
      to_words f2tfe7
    else ok xw
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) res { «end» := 4#usize }
  let s1 ← lift (Array.to_slice xw1)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
  let res1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64)) res1 { start := 4#usize }
  let s4 ← lift (Array.to_slice y)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s3 s4
  let res2 := index_mut_back1 s5
  ok (true, res2)

theorem finish_spec (x : Fe) (hx : Tight x) (xw y : Std.Array U64 4#usize) (hxw : wordsNat xw.val = (fe x).val)
    (sign : U64) (res : Std.Array U64 8#usize) :
    finish x xw y sign res ⦃ r => r.1 = true ∧
      pairNat r.2.val = (if (fe x).val % 2 = sign.val then (fe x).val else (-fe x).val, wordsNat y.val) ⦄ := by
  unfold finish
  have hl : xw.val.length = 4 := xw.property
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have hp : i4.val = (fe x).val % 2 := by
    rw [h4, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ← hxw,
      wordsNat_four _ hl, h3, getElem!_pos xw.val 0 (by omega)]
    omega
  apply WP.spec_bind (Pₘ := fun w : Std.Array U64 4#usize =>
    wordsNat w.val = if (fe x).val % 2 = sign.val then (fe x).val else (-fe x).val)
  · have he : (i4 != sign) = true ↔ ¬ (fe x).val % 2 = sign.val := by
      rw [bne_iff_ne, ← hp]
      exact not_congr ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
    split
    · rw [ite_eq_right (he.mp ‹_›)]
      step as ⟨n, tn, en⟩
      step as ⟨w, hw⟩
      rw [hw, en]
    · rw [ite_eq_left (not_not.mp (mt he.mpr ‹_›)), WP.spec_ok]
      exact hxw
  · intro w hw
    apply WP.spec_mono (store_spec res w y)
    rintro r ⟨h1, h2⟩
    exact ⟨h1, by rw [pairNat_words h2, hw]⟩

/-- Decoding from a root of `u / v`, which refuses a zero root of odd parity. -/
theorem root_spec (n : Nat) (hn : n < 2 ^ 256) (hy : n % 2 ^ 255 < p25519) (x : Fe) (hx : Tight x)
    (hX : (dF * (n % 2 ^ 255 : Nat) ^ 2 + 1) * fe x ^ 2 = (n % 2 ^ 255 : Nat) ^ 2 - 1)
    (y : Std.Array U64 4#usize) (hyw : wordsNat y.val = n % 2 ^ 255)
    (sign : U64) (hs : sign.val = n / 2 ^ 255) (z : Std.Array U64 8#usize) :
    (do
      let xw ← to_words x
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 xw (Array.repeat 4#usize 0#u64)
      if b
      then
        if sign = 1#u64
        then ok (false, z)
        else finish x xw y sign z
      else finish x xw y sign z) ⦃ r =>
      (r.1 = true ↔ edValidEncode n) ∧ (edValidEncode n → pairNat r.2.val = edModEncodePair (edDecode n)) ⦄ := by
  have hz : wordsNat (Array.repeat 4#usize 0#u64).val = 0 := by decide
  step as ⟨xw, hxw⟩
  step as ⟨b, hb⟩
  rw [hz, hxw, ZMod.val_eq_zero] at hb
  have fin : (fe x = 0 → n / 2 ^ 255 = 0) → finish x xw y sign z ⦃ r =>
      (r.1 = true ↔ edValidEncode n) ∧ (edValidEncode n → pairNat r.2.val = edModEncodePair (edDecode n)) ⦄ := by
    intro h0
    obtain ⟨hv, hd⟩ := decode_of_root hn hy hX h0
    apply WP.spec_mono (finish_spec x hx xw y hxw sign z)
    rintro r ⟨h1, h2⟩
    exact ⟨by simp only [h1, hv], fun _ => by rw [h2, hd, hs, hyw]⟩
  split
  · have hx0 : fe x = 0 := hb.mp ‹_›
    split
    · have hs1 : n / 2 ^ 255 = 1 := by rw [← hs, ‹sign = _›]; rfl
      have hv : ¬ edValidEncode n := by
        intro h
        obtain ⟨-, -, X, hX', h0⟩ := exists_root h
        have : X = 0 := by
          have := mul_left_cancel₀ (d_mul_sq_add_one_ne_zero _) (hX'.trans hX.symm)
          rw [hx0, zero_pow two_ne_zero] at this
          exact pow_eq_zero_iff two_ne_zero |>.mp this
        rw [h0 this] at hs1
        exact absurd hs1 (by decide)
      simp [hv]
    · apply fin
      intro _
      have : sign.val ≠ 1 := fun h => ‹¬ sign = 1#u64› (UScalar.eq_of_val_eq h)
      omega
  · exact fin fun h => absurd (hb.mpr h) ‹_›

@[step]
theorem edwards25519_decode_spec (z : Std.Array U64 8#usize) (c : Std.Array U8 32#usize) :
    edwards25519_decode z c ⦃ r =>
      (r.1 = true ↔ edValidEncode (leNat c.val)) ∧
        (edValidEncode (leNat c.val) → pairNat r.2.val = edModEncodePair (edDecode (leNat c.val))) ⦄ := by
  unfold edwards25519_decode
  have hn : leNat c.val < 2 ^ 256 := by
    have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := c.val.map (·.val)) (by norm_num)
      (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.hBounds)
    simpa [leNat, c.property] using this
  generalize hN : leNat c.val = n at *
  step as ⟨w, hw⟩
  rw [hN] at hw
  have hwl : w.val.length = 4 := w.property
  step as ⟨i, hi⟩
  step as ⟨sign, hsign⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨w1, hw1⟩
  have e4 := wordsNat_four w.val hwl
  have hi3 : w.val[3]! = i := by rw [hi, getElem!_pos w.val 3 (by omega)]
  rw [hw, hi3] at e4
  have b0 := w.val[0]!.hBounds
  have b1 := w.val[1]!.hBounds
  have b2 := w.val[2]!.hBounds
  have b3 := i.hBounds
  simp only [UScalarTy.numBits] at b0 b1 b2 b3
  have hs : sign.val = n / 2 ^ 255 := by
    rw [hsign, Nat.shiftRight_eq_div_pow]
    omega
  have hi2 : i2.val = i.val % 2 ^ 63 := by
    rw [h2, UScalar.val_and, h1, show U64.rMax >>> 1 = 2 ^ 63 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hy : wordsNat w1.val = n % 2 ^ 255 := by
    have hl1 : w1.val.length = 4 := w1.property
    rw [wordsNat_four _ hl1, hw1, Std.Array.set_val_eq]
    have hg : ∀ j, (w.val.set 3 i2)[j]! = if j = 3 then i2 else w.val[j]! := by
      intro j
      by_cases hj : j < 4
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_set, getElem!_pos w.val j (by omega)]
        simp only [eq_comm]
      · rw [getElem!_neg _ j (by simp; omega), getElem!_neg _ j (by omega), ite_eq_right (by omega)]
    simp only [UScalar.ofNatCore_val_eq, hg, hi2, reduceIte, show (0 : Nat) = 3 ↔ False by decide,
      show (1 : Nat) = 3 ↔ False by decide, show (2 : Nat) = 3 ↔ False by decide]
    omega
  step as ⟨y, ty, ey⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hyp : wordsNat a.val = wordsNat w1.val ↔ n % 2 ^ 255 < p25519 := by
    rw [ha, ey, Nat.mod_eq_of_lt (by omega), hy, ZMod.val_natCast]
    constructor
    · intro h
      rw [← h]
      exact Nat.mod_lt _ p25519_prime.pos
    · exact Nat.mod_eq_of_lt
  split
  · have hv : ¬ edValidEncode n := fun h => hb.mp ‹_› (hyp.mpr (exists_root h).2.1)
    simp [hv]
  have hlt : n % 2 ^ 255 < p25519 := hyp.mp (not_not.mp (mt hb.mpr ‹_›))
  have ey' : fe y = (n % 2 ^ 255 : Nat) := by rw [ey, hy, Nat.mod_mod]
  step as ⟨yy, _, eyy⟩
  step as ⟨o, _, eo⟩
  step as ⟨u', _, eu'⟩
  step as ⟨u, _, eu⟩
  step with mul_tt_spec _ _ ‹Tight yy› d_tight as ⟨t, _, et⟩
  step as ⟨v', _, ev'⟩
  step as ⟨v, _, ev⟩
  step as ⟨vv, _, evv⟩
  step as ⟨v3, _, ev3⟩
  step as ⟨uv3, _, euv3⟩
  step as ⟨v4, _, ev4⟩
  step as ⟨uv7, _, euv7⟩
  step as ⟨pw, _, epw⟩
  step as ⟨x, tx, ex⟩
  step as ⟨xx, _, exx⟩
  step as ⟨vx, _, evx⟩
  step as ⟨vxx, evxx⟩
  step as ⟨a1, ea1⟩
  step as ⟨b1, hb1⟩
  have hu : fe u = (n % 2 ^ 255 : Nat) ^ 2 - 1 := by rw [eu, eu', eyy, eo, ey']
  have hv : fe v = dF * (n % 2 ^ 255 : Nat) ^ 2 + 1 := by rw [ev, ev', et, eyy, eo, ey', fe_d, mul_comm]
  have hx : fe x = rootCandidate (fe u) (fe v) := by
    rw [ex, epw, euv7, ev4, euv3, ev3, evv, rootCandidate]
    ring_nf
  have hvx : fe vx = fe v * rootCandidate (fe u) (fe v) ^ 2 := by rw [evx, exx, hx]
  rw [evxx, ea1, ne_eq, (ZMod.val_injective _).eq_iff] at hb1
  split
  · step as ⟨nu, _, enu⟩
    step as ⟨a2, ea2⟩
    step as ⟨b2, hb2⟩
    rw [evxx, ea2, ne_eq, (ZMod.val_injective _).eq_iff, enu] at hb2
    split
    · have hnv : ¬ edValidEncode n := fun h => by
        obtain ⟨-, -, X, hX, -⟩ := exists_root h
        rcases rootCandidate_sq (u := fe u) (v := fe v) (X := X) (hv ▸ d_mul_sq_add_one_ne_zero _)
          (by rw [hv, hu]; exact hX) with h | h <;>
          rw [← hvx] at h
        · exact hb1.mp ‹_› h
        · exact hb2.mp ‹_› h
      simp [hnv]
    · have h2 : fe vx = -fe u := not_not.mp (mt hb2.mpr ‹_›)
      step with mul_tt_spec _ _ tx sqrt_m1_tight as ⟨x1, tx1, ex1⟩
      refine root_spec n hn hlt x1 tx1 ?_ w1 hy sign hs z
      rw [← hv, ← hu, ex1, mul_pow, fe_sqrt_m1, hx]
      linear_combination -(hvx.symm.trans h2)
  · have h2 : fe vx = fe u := not_not.mp (mt hb1.mpr ‹_›)
    refine root_spec n hn hlt x tx ?_ w1 hy sign hs z
    rw [← hv, ← hu, hx, ← hvx, h2]

end rind.portable.edwards
