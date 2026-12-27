module
public import Rind.Portable.Curve25519.OddTable
public import Rind.Portable.Curve25519.Select
public import Rind.Portable.Curve25519.Decode
public import Rind.Portable.Edwards.Ed25519Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards
open rind.portable.edwards.Naf (nafVal nafDigit unsigned_abs_spec rev_next_spec)

/-!
# `low::portable::curve25519`'s multi-scalar multiplication

`edwards25519_msm` writes `[base]B + [s₀]P₀ + [s₁]P₁` in projective
coordinates. It is Straus's method over the non-adjacent forms that
`Rind.Portable.Edwards.Ed25519Naf` proves: each step doubles the sum and adds
each digit's multiple, from `BASE` and `BASE128` for `base`'s halves and from
tables of the points' odd multiples that it builds.
-/

namespace rind.portable.edwards
open rind.portable.low.portable.curve25519 rind.portable.edwards.low.portable.curve25519

/-! ## Cached points -/

/-- `q` holds `P` as `(y + x, y - x, 1, 2dxy)` times a common factor. -/
structure IsCac (q : Cached) (P : Point dF) : Prop where
  yplusx : Loose q.yplusx
  yminusx : Loose q.yminusx
  z : Tight q.z
  t2d : Tight q.t2d
  coords : IsCached P (fe q.yminusx) (fe q.yplusx) (2 * fe q.z) (fe q.t2d)

theorem d2_tight : Tight tables.D2 := by
  unfold tables.D2 Tight
  decide +kernel

theorem fe_d2 : fe tables.D2 = 2 * dF := by
  unfold tables.D2
  decide +kernel

@[step]
theorem extended_cached_spec (p : Extended) (P : Point dF) (hp : IsExt p P) :
    Extended.cached p ⦃ r => IsCac r P ⦄ := by
  obtain ⟨hx, hy, hz, ht, hZ, eX, eY, eT⟩ := hp
  unfold Extended.cached
  step as ⟨s, ts, es⟩
  step as ⟨d, td, ed⟩
  step with mul_tt_spec _ _ ht d2_tight as ⟨t, tt, et⟩
  refine ⟨ts, td, hz, tt, fe p.z, hZ, ?_, ?_, rfl, ?_⟩
  · rw [ed, eX, eY]
    ring
  · rw [es, eX, eY]
    ring
  · rw [et, fe_d2, eT]
    ring

@[step]
theorem add_cached_spec (p : Extended) (q : Cached) (P Q : Point dF) (hp : IsExt p P) (hq : IsCac q Q) :
    Extended.add_cached p q ⦃ r => IsComp r (P + Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  obtain ⟨hyp, hym, hqz, hxy, hc⟩ := hq
  unfold Extended.add_cached
  step as ⟨s, _, es⟩
  step as ⟨pp, _, epp⟩
  step as ⟨d, _, ed⟩
  step as ⟨mm, _, emm⟩
  step as ⟨t, _, et⟩
  step as ⟨zz, _, ezz⟩
  step as ⟨zz', _, ezz'⟩
  step as ⟨z2, _, ez2⟩
  step as ⟨x', tx, ex⟩
  step as ⟨y', ty, ey⟩
  step as ⟨z', tz, ez⟩
  step as ⟨t', tt, et'⟩
  refine ⟨tx, ty, tz, tt, ?_⟩
  convert h.add hc using 1 <;>
    simp only [ex, ey, ez, et', ez2, ezz', ezz, et, emm, ed, epp, es] <;> ring

@[step]
theorem sub_cached_spec (p : Extended) (q : Cached) (P Q : Point dF) (hp : IsExt p P) (hq : IsCac q Q) :
    Extended.sub_cached p q ⦃ r => IsComp r (P - Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  obtain ⟨hyp, hym, hqz, hxy, hc⟩ := hq
  unfold Extended.sub_cached
  step as ⟨s, _, es⟩
  step as ⟨pp, _, epp⟩
  step as ⟨d, _, ed⟩
  step as ⟨mm, _, emm⟩
  step as ⟨t, _, et⟩
  step as ⟨zz, _, ezz⟩
  step as ⟨zz', _, ezz'⟩
  step as ⟨z2, _, ez2⟩
  step as ⟨x', tx, ex⟩
  step as ⟨y', ty, ey⟩
  step as ⟨z', tz, ez⟩
  step as ⟨t', tt, et'⟩
  refine ⟨tx, ty, tz, tt, ?_⟩
  rw [sub_eq_add_neg]
  convert h.add hc.neg using 1 <;>
    simp only [ex, ey, ez, et', ez2, ezz', ezz, et, emm, ed, epp, es] <;> ring

@[step]
theorem sub_affine_spec (p : Extended) (q : Affine) (P Q : Point dF) (hp : IsExt p P) (hq : IsAff q Q) :
    Extended.sub_affine p q ⦃ r => IsComp r (P - Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  obtain ⟨hyp, hym, hxy, hc⟩ := hq
  have hyp' := hyp.loose
  have hym' := hym.loose
  unfold Extended.sub_affine
  step as ⟨s, _, es⟩
  step as ⟨pp, _, epp⟩
  step as ⟨d, _, ed⟩
  step as ⟨mm, _, emm⟩
  step as ⟨t, _, et⟩
  step as ⟨zz, _, ezz⟩
  step as ⟨z2, _, ez2⟩
  step as ⟨x', tx, ex⟩
  step as ⟨y', ty, ey⟩
  step as ⟨z', tz, ez⟩
  step as ⟨t', tt, et'⟩
  refine ⟨tx, ty, tz, tt, ?_⟩
  rw [sub_eq_add_neg]
  convert h.add hc.neg using 1 <;>
    simp only [ex, ey, ez, et', ez2, ezz, et, emm, ed, epp, es] <;> ring

/-! ## Digits -/

/-- A nonzero digit's row. -/
theorem digit_index {A : Int} {d : Int} (h : nafDigit A d) (h0 : d ≠ 0) :
    2 * (d.natAbs / 2) + 1 = d.natAbs ∧ (d.natAbs : Int) < A := by
  unfold nafDigit at h
  omega

/-- The first `n` entries of `t` hold the odd multiples of `X`. -/
def IsTable (t : Std.Array Cached 8#usize) (X : Point dF) (n : Nat) : Prop :=
  ∀ i (h : i < t.val.length), i < n → IsCac t.val[i] ((2 * i + 1) • X)

/-- A digit's multiple, from its magnitude's. -/
theorem digit_smul (d : Int) (X P : Point dF) :
    (0 < d → P + (d.natAbs : Nat) • X = P + d • X) ∧ (d < 0 → P - (d.natAbs : Nat) • X = P + d • X) := by
  constructor <;> intro h
  · rw [← natCast_zsmul, Int.natAbs_of_nonneg h.le]
  · rw [← natCast_zsmul, Int.ofNat_natAbs_of_nonpos h.le, neg_smul, sub_neg_eq_add]

@[step]
theorem add_cached_digit_spec (c : Completed) (table : Std.Array Cached 8#usize) (digit : I8) (P X : Point dF)
    (hc : IsComp c P) (ht : IsTable table X 8) (hd : nafDigit 16 digit.val) :
    add_cached_digit c table digit ⦃ r => IsComp r (P + digit.val • X) ⦄ := by
  have hl : table.val.length = 8 := table.property
  unfold add_cached_digit
  split
  · rename_i h
    simpa [h] using hc
  · rename_i h
    have h0 : digit.val ≠ 0 := fun e => h (IScalar.eq_of_val_eq e)
    obtain ⟨h1, h2⟩ := digit_index hd h0
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    have hv : (core.convert.num.FromUsizeU8.from i1).val = digit.val.natAbs / 2 := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, hi1, hi]
    step as ⟨q, hq⟩
    have hq' : IsCac q (digit.val.natAbs • X) := by
      have := ht (core.convert.num.FromUsizeU8.from i1).val (by omega) (by omega)
      rw [← hq] at this
      rwa [hv, h1] at this
    split
    · step as ⟨e, he⟩
      step as ⟨r, hr⟩
      rwa [(digit_smul _ X P).1 (by scalar_tac)] at hr
    · step as ⟨e, he⟩
      step as ⟨r, hr⟩
      rwa [(digit_smul _ X P).2 (by scalar_tac)] at hr

theorem slice_rowLimbs (t : List Limb) (r m : Nat) (hm : m < 3) :
    (t.slice (r * 3 * nLimbs) ((r + 1) * 3 * nLimbs)).slice (m * nLimbs) ((m + 1) * nLimbs) = rowLimbs t r m := by
  simp only [List.slice, rowLimbs, List.drop_take, List.take_take, List.drop_drop, nLimbs]
  congr 1
  · omega
  · congr 1
    omega

/-- A row's coordinates, once its limbs fill an `Affine`. -/
theorem isAff_of_row {t : BaseTable} {X : Point dF} (ht : IsOddTable t X) {i : Nat} (hi : i < 64) {q : Affine}
    (h0 : q.yplusx.val = rowLimbs t.val i 0) (h1 : q.yminusx.val = rowLimbs t.val i 1)
    (h2 : q.xy2d.val = rowLimbs t.val i 2) : IsAff q ((2 * i + 1) • X) := by
  have hc := ht.coords i hi
  rw [← h0, ← h1, ← h2] at hc
  exact ⟨fun n hn => h0 ▸ ht.tight i hi 0 (by omega) n hn, fun n hn => h1 ▸ ht.tight i hi 1 (by omega) n hn,
    fun n hn => h2 ▸ ht.tight i hi 2 (by omega) n hn, hc⟩

@[step]
theorem add_affine_digit_spec (c : Completed) (table : BaseTable) (digit : I8) (P X : Point dF)
    (hc : IsComp c P) (ht : IsOddTable table X) (hd : nafDigit 128 digit.val) :
    add_affine_digit c table digit ⦃ r => IsComp r (P + digit.val • X) ⦄ := by
  have hl : table.val.length = 64 * (3 * nLimbs) := table.property
  unfold add_affine_digit
  split
  · rename_i h
    simpa [h] using hc
  · rename_i h
    have h0 : digit.val ≠ 0 := fun e => h (IScalar.eq_of_val_eq e)
    obtain ⟨h1, h2⟩ := digit_index hd h0
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [lift, bind_ok]
    have hv : (core.convert.num.FromUsizeU8.from i1).val = digit.val.natAbs / 2 := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, hi1, hi]
    generalize core.convert.num.FromUsizeU8.from i1 = i2 at *
    unfold rind.portable.low.portable.curve25519.N
    simp only [nLimbs] at hl
    step as ⟨s, back, hs, hback⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨s1, hs1, hs1l⟩
    have hsl : s.length = s1.length := by
      rw [hs1l, Slice.length, hs, Array.repeat_val, List.length_replicate, UScalar.ofNatCore_val_eq]
      omega
    step as ⟨s2, hs2⟩
    step with affine_spec as ⟨q, hq0, hq1, hq2⟩
    have hrow : (back s2).val = table.val.slice (i2.val * 3 * nLimbs) ((i2.val + 1) * 3 * nLimbs) := by
      rw [hback, Array.from_slice_val _ _ (by rw [← Slice.length, hs2, ← hsl, Slice.length, hs]; simp), hs2, hs1,
        Array.val_to_slice, h4, h3, h7, h6, h5]
    have hq : IsAff q (digit.val.natAbs • X) := by
      rw [hrow] at hq0 hq1 hq2
      have hr := fun m hm => slice_rowLimbs table.val i2.val m hm
      have := isAff_of_row ht (i := i2.val) (by omega) (hq0.trans (by rw [← hr 0 (by omega)]; simp))
        (hq1.trans (by rw [← hr 1 (by omega)]; simp)) (hq2.trans (hr 2 (by omega)))
      rwa [hv, h1] at this
    split
    · step as ⟨e, he⟩
      step as ⟨r, hr⟩
      rwa [(digit_smul _ X P).1 (by scalar_tac)] at hr
    · step as ⟨e, he⟩
      step as ⟨r, hr⟩
      rwa [(digit_smul _ X P).2 (by scalar_tac)] at hr

/-! ## The points' tables -/

@[step]
theorem word4_spec (x : Slice U64) (hx : x.length = 4) :
    word4 x ⦃ r => r.val = x.val ⦄ := by
  unfold word4
  step as ⟨s, back, hs, hback⟩
  have hsl : s.length = x.length := by
    rw [hx, Slice.length, hs, Array.repeat_val, List.length_replicate, UScalar.ofNatCore_val_eq]
  step as ⟨s1, hs1⟩
  rw [hback, Array.from_slice_val _ _ (by rw [hs1]; exact hx), hs1]

theorem odd_multiples_loop_spec (twice : Extended) (table : Std.Array Cached 8#usize) (X : Point dF)
    (h2 : IsExt twice (2 • X)) (ht : IsTable table X 1) :
    odd_multiples_loop twice table 1#usize ⦃ r => IsTable r X 8 ⦄ := by
  unfold odd_multiples_loop
  apply loop.spec_decr_nat (fun s => 8 - s.2.val) (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 8 ∧ IsTable s.1 X s.2.val)
  · rintro ⟨t, i⟩ ⟨hi1, hi8, h⟩
    dsimp only at hi1 hi8 h ⊢
    unfold odd_multiples_loop.body
    have hl : t.val.length = 8 := t.property
    split
    · step as ⟨i1, h1⟩
      step as ⟨c, hc⟩
      have hc' : IsCac c ((2 * i1.val + 1) • X) := hc ▸ h i1.val (by scalar_tac) (by omega)
      step as ⟨c1, hc1⟩
      step as ⟨e, he⟩
      step as ⟨c2, hc2⟩
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj hjl
      rw [← add_smul, show 2 + (2 * i1.val + 1) = 2 * i.val + 1 by omega] at hc2
      subst ha
      simp only [Std.Array.set_val_eq, List.getElem_set]
      split
      · rename_i e
        exact e ▸ hc2
      · exact h j (by simpa using hj) (by omega)
    · simp only [WP.spec_ok]
      rwa [show i.val = 8 by scalar_tac] at h
  · exact ⟨by simp, by simp, ht⟩

/-- Extended coordinates as s2n-bignum's specs state them. -/
theorem isExtended_of_ex {P : Point dF} {q : List U64} (h : ExProjective (ofPoint P) q) :
    IsExtended P (wordsNat (q.take 4) : Fp) (wordsNat ((q.drop 4).take 4) : Fp) (wordsNat ((q.drop 8).take 4) : Fp)
      (wordsNat ((q.drop 12).take 4) : Fp) := by
  obtain ⟨⟨-, -, hz, hz0, hX, hY⟩, -, hT⟩ := h
  have hX' := (ZMod.intCast_eq_intCast_iff _ _ p25519).mpr hX
  have hY' := (ZMod.intCast_eq_intCast_iff _ _ p25519).mpr hY
  have hT' := (ZMod.intCast_eq_intCast_iff _ _ p25519).mpr hT
  push_cast [cast_ofPoint_fst, cast_ofPoint_snd] at hX' hY' hT'
  have hZ : (wordsNat ((q.drop 8).take 4) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hz0) hz
  refine ⟨hZ, by rw [hX', mul_comm], by rw [hY', mul_comm], mul_right_cancel₀ hZ ?_⟩
  rw [hT', hX', hY']
  ring

theorem isTable_repeat (c : Cached) (X : Point dF) (h : IsCac c X) : IsTable (Std.Array.repeat 8#usize c) X 1 := by
  intro i hi h1
  obtain rfl : i = 0 := by omega
  simpa [Std.Array.repeat_val] using h

@[step]
theorem odd_multiples_spec (p : Std.Array U64 16#usize) (X : Point dF) (hp : ExProjective (ofPoint X) p.val) :
    odd_multiples p ⦃ r => IsTable r X 8 ⦄ := by
  have hl : p.val.length = 16 := p.property
  obtain ⟨⟨bx, by', bz, -, -, -⟩, bt, -⟩ := id hp
  have hE := isExtended_of_ex hp
  have hlt := p25519_lt
  have hcast : ∀ n, n < p25519 → ((n % 2 ^ 255 : Nat) : Fp) = n := fun n hn => by rw [Nat.mod_eq_of_lt (by omega)]
  unfold odd_multiples
  step as ⟨s, hs, hsl⟩
  step as ⟨a, ha⟩
  step as ⟨x, tx, ex⟩
  step as ⟨s1, hs1, hsl1⟩
  step as ⟨a1, ha1⟩
  step as ⟨y, ty, ey⟩
  step as ⟨s2, hs2, hsl2⟩
  step as ⟨a2, ha2⟩
  step as ⟨z, tz, ez⟩
  step as ⟨s3, hs3, hsl3⟩
  step as ⟨a3, ha3⟩
  step as ⟨t, tt, et⟩
  have hp' : IsExt { x := x, y := y, z := z, t := t } X := by
    refine ⟨tx, ty, tz, tt, ?_⟩
    simp only [Array.val_to_slice, List.slice, List.drop_zero] at hs hs1 hs2 hs3
    have h3 : (p.val.drop 12).take 4 = p.val.drop 12 := List.take_of_length_le (by simp [hl])
    rw [h3] at hE bt
    rw [ex, ey, ez, et, ha, ha1, ha2, ha3, hs, hs1, hs2, hs3, hcast _ bx, hcast _ by', hcast _ bz, hcast _ bt]
    exact hE
  step as ⟨p1, hp1⟩
  step as ⟨c, hc⟩
  step as ⟨twice, h2⟩
  rw [← two_smul Nat] at h2
  step as ⟨c1, hc1⟩
  exact odd_multiples_loop_spec twice _ X h2 (isTable_repeat c1 X hc1)

/-! ## The loop -/

/-- Reading digit `i` of form `k`. -/
theorem digit_at {β : Type} (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (i : Usize) (hi : i.val < 257)
    (k : Usize) (hk : k.val < 4) {f : I8 → Result β} {Q : β → Prop}
    (h : ∀ d : I8, d = ((nafs.val[k.val]!).val[i.val]!) → f d ⦃ Q ⦄) :
    (do let a ← Array.index_usize nafs k; let d ← Array.index_usize a i; f d) ⦃ Q ⦄ := by
  have hl : nafs.val.length = 4 := nafs.property
  step as ⟨a, ha⟩
  have hal : a.val.length = 257 := a.property
  step as ⟨d, hd⟩
  apply h
  rw [hd, getElem!_pos nafs.val k.val (by omega), ← ha, getElem!_pos a.val i.val (by omega)]

/-- A point of the group as one of the curve's. -/
def toP (g : EdG) : Point dF := toPoint g.1 g.2

theorem ofPoint_toP (g : EdG) : ofPoint (toP g) = g.1 := ofPoint_toPoint g.1 g.2

theorem ofPoint_inj {P Q : Point dF} (h : ofPoint P = ofPoint Q) : P = Q :=
  Point.ext (Prod.ext (by rw [← cast_ofPoint_fst, h, cast_ofPoint_fst]) (by rw [← cast_ofPoint_snd, h, cast_ofPoint_snd]))

theorem toP_mul (g h : EdG) : toP (g * h) = toP g + toP h :=
  ofPoint_inj (by rw [ofPoint_toP, ← edMul_ofPoint, ofPoint_toP, ofPoint_toP, EdG.mul_val])

/-- `toP` as a homomorphism. -/
def toPHom : EdG →* Multiplicative (Point dF) where
  toFun g := Multiplicative.ofAdd (toP g)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofPoint_inj
    change ofPoint (toP 1) = ofPoint 0
    rw [ofPoint_toP, ← edId_ofPoint]
    rfl
  map_mul' g h := by rw [toP_mul]; rfl

theorem toP_one : toP 1 = 0 := toPHom.map_one

theorem toP_zpow (g : EdG) (n : Int) : toP (g ^ n) = n • toP g := toPHom.map_zpow g n

theorem toP_pow (g : EdG) (n : Nat) : toP (g ^ n) = n • toP g := toPHom.map_pow g n

/-- Every digit from `t` up is zero. -/
def ZeroFrom (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (t : Nat) : Prop :=
  ∀ k < 4, ∀ j, t ≤ j → j < 257 → ((nafs.val[k]!).val[j]!).val = 0

@[step]
theorem top_spec (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) :
    top nafs ⦃ t => t.val ≤ 257 ∧ ZeroFrom nafs t.val ⦄ := by
  have hl : nafs.val.length = 4 := nafs.property
  have hr : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  unfold top
  step as ⟨iter, hiter⟩
  unfold top_loop
  apply loop.spec_decr_nat (fun it => it.iter.end.val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.end.val ≤ 257 ∧ ZeroFrom nafs it.iter.end.val)
  · rintro it ⟨h0, h257, hz⟩
    unfold top_loop.body
    step as ⟨o, it1, hs, ho⟩
    split at ho
    · obtain ⟨rfl, hi⟩ := ho
      generalize hie : it1.iter.end = i at *
      simp only
      have hz1 : ZeroFrom nafs (i.val + 1) := hi ▸ hz
      have hdone : ∀ i2 : Usize, i2.val = i.val + 1 → i2.val ≤ 257 ∧ ZeroFrom nafs i2.val :=
        fun i2 h => ⟨by omega, h ▸ hz1⟩
      have hne : ∀ d : I8, ¬(d != 0#i8) = true → d.val = 0 := by
        intro d hd
        simpa using hd
      apply digit_at nafs i (by omega) 0#usize (by simp)
      intro d0 e0
      split
      · step as ⟨i2, h2⟩; exact hdone _ h2
      rename_i n0
      apply digit_at nafs i (by omega) 1#usize (by simp)
      intro d1 e1
      split
      · step as ⟨i2, h2⟩; exact hdone _ h2
      rename_i n1
      apply digit_at nafs i (by omega) 2#usize (by simp)
      intro d2 e2
      split
      · step as ⟨i2, h2⟩; exact hdone _ h2
      rename_i n2
      apply digit_at nafs i (by omega) 3#usize (by simp)
      intro d3 e3
      split
      · step as ⟨i2, h2⟩; exact hdone _ h2
      rename_i n3
      simp only [WP.spec_ok, hie, hs]
      refine ⟨h0, by omega, ?_, by omega⟩
      intro k hk j hj hj'
      rcases Nat.lt_or_ge i.val j with hlt | hle
      · exact hz1 k hk j hlt hj'
      · obtain rfl : j = i.val := by omega
        interval_cases k
        · exact e0 ▸ hne _ n0
        · exact e1 ▸ hne _ n1
        · exact e2 ▸ hne _ n2
        · exact e3 ▸ hne _ n3
    · subst ho
      simp only [WP.spec_ok]
      refine ⟨by simp, ?_⟩
      rwa [show it.iter.end.val = 0 by omega] at hz
  · simp [hiter, ZeroFrom]
    omega

/-- The base point as one of the group. -/
def gB : EdG := ⟨edB, edOnCurve_B⟩

/-- The sum the digits from `i` up name, as a point. -/
noncomputable def sumP (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (P0 P1 : EdG) (i : Nat) : Point dF :=
  toP (Msm.acc nafs gB (gB ^ 2 ^ 128) P0 P1 i)

theorem msm_loop_spec (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (table0 table1 : Std.Array Cached 8#usize)
    (P0 P1 : EdG)
    (hd : ∀ k < 4, ∀ j < 257, nafDigit (if k < 2 then 128 else 16) (nafs.val[k]!.val[j]!).val)
    (h0 : IsTable table0 (toP P0) 8) (h1 : IsTable table1 (toP P1) 8)
    (i : Usize) (hi : i.val ≤ 257) (a : Projective) (ha : IsProj a (sumP nafs P0 P1 i.val)) :
    edwards25519_msm_loop nafs table0 table1 i a ⦃ r => IsProj r (sumP nafs P0 P1 0) ⦄ := by
  have hl : nafs.val.length = 4 := nafs.property
  unfold edwards25519_msm_loop
  apply loop.spec_decr_nat (fun x => x.1.val)
    (fun x => x.1.val ≤ 257 ∧ IsProj x.2 (sumP nafs P0 P1 x.1.val))
  · rintro ⟨i, a⟩ ⟨hi, ha⟩
    simp only at hi ha ⊢
    unfold edwards25519_msm_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hS := congrArg toP (Msm.acc_step nafs gB (gB ^ 2 ^ 128) P0 P1 i1.val (by omega))
      simp only [toP_mul, toP_zpow, toP_pow] at hS
      rw [show i1.val + 1 = i.val by omega] at hS
      have q0 := hd 0 (by omega) i1.val (by omega)
      have q1 := hd 1 (by omega) i1.val (by omega)
      have q2 := hd 2 (by omega) i1.val (by omega)
      have q3 := hd 3 (by omega) i1.val (by omega)
      simp only [show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
        show ¬ (2 : ℕ) < 2 from by decide, show ¬ (3 : ℕ) < 2 from by decide, ↓reduceIte] at q0 q1 q2 q3
      step as ⟨c, hc⟩
      apply digit_at nafs i1 (by omega) 0#usize (by simp)
      intro d0 e0
      step with add_affine_digit_spec c _ d0 _ _ hc base_table (e0 ▸ q0) as ⟨c1, hc1⟩
      apply digit_at nafs i1 (by omega) 1#usize (by simp)
      intro d1 e1
      step with add_affine_digit_spec c1 _ d1 _ _ hc1 base128_table (e1 ▸ q1) as ⟨c2, hc2⟩
      apply digit_at nafs i1 (by omega) 2#usize (by simp)
      intro d2 e2
      step with add_cached_digit_spec c2 _ d2 _ _ hc2 h0 (e2 ▸ q2) as ⟨c3, hc3⟩
      apply digit_at nafs i1 (by omega) 3#usize (by simp)
      intro d3 e3
      step with add_cached_digit_spec c3 _ d3 _ _ hc3 h1 (e3 ▸ q3) as ⟨c4, hc4⟩
      step as ⟨r, hr⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [sumP, hS]
      rw [e0, e1, e2, e3] at hr
      exact hr
    · rename_i hz
      have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at ha
  · exact ⟨hi, ha⟩

/-- Three field elements' words, as `store` writes them, name the point. -/
theorem projective_of_isProj {p : Projective} {P : Point dF} (h : IsProj p P) {q : List U64}
    (hx : wordsNat (q.take 4) = (fe p.x).val) (hy : wordsNat ((q.drop 4).take 4) = (fe p.y).val)
    (hz : wordsNat ((q.drop 8).take 4) = (fe p.z).val) : rind.spec.Projective (ofPoint P) q := by
  obtain ⟨T, hz0, hX, hY, -⟩ := h.coords
  have hcast : ∀ a : Fp, ((a.val : Int) : Fp) = a := fun a => by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨hx ▸ ZMod.val_lt _, hy ▸ ZMod.val_lt _, hz ▸ ZMod.val_lt _, ?_, ?_, ?_⟩
  · rw [hz]
    exact fun h => hz0 ((ZMod.val_eq_zero _).mp h)
  · rw [hx, hz, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, hcast, hcast, cast_ofPoint_fst, hX, mul_comm]
  · rw [hy, hz, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, hcast, hcast, cast_ofPoint_snd, hY, mul_comm]

/-- `edwards25519_msm` writes `[base]B + [s₀]P₀ + [s₁]P₁` in projective
coordinates, for two points of the group in extended ones. -/
@[step]
theorem msm_point_spec (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (P₀ P₁ : EdPoint) (hP₀ : edOnCurve P₀) (hP₁ : edOnCurve P₁)
    (h₀ : ExProjective P₀ (points.val[0]!).val) (h₁ : ExProjective P₁ (points.val[1]!).val) :
    edwards25519_msm res base scalars points ⦃ r =>
      rind.spec.Projective (edMul (edMul (edPow edB (wordsNat base.val)) (edPow P₀ (wordsNat (scalars.val[0]!).val)))
        (edPow P₁ (wordsNat (scalars.val[1]!).val))) r.val ⦄ := by
  have hpl : points.val.length = 2 := points.property
  have hresl : res.val.length = 12 := res.property
  unfold edwards25519_msm
  step as ⟨nafs, hd, h0v, h1v, h2v, h3v⟩
  step as ⟨a, ha⟩
  step with odd_multiples_spec a (toP ⟨P₀, hP₀⟩)
    (by rw [ofPoint_toP, ha, ← getElem!_pos points.val _ (by omega)]; exact h₀) as ⟨t0, ht0⟩
  step as ⟨a1, ha1⟩
  step with odd_multiples_spec a1 (toP ⟨P₁, hP₁⟩)
    (by rw [ofPoint_toP, ha1, ← getElem!_pos points.val _ (by omega)]; exact h₁) as ⟨t1, ht1⟩
  step as ⟨i, hi, hz⟩
  have hrow : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  have hzero : ∀ k : ℕ, k < 4 → nafVal ((nafs.val[k]!).val.drop i.val) = 0 := by
    intro k hk
    apply Msm.nafVal_eq_zero
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_drop, hrow] at hm
    rw [List.getElem_drop, ← getElem!_pos (nafs.val[k]!).val _ (by first | omega | (rw [hrow]; omega))]
    exact hz k hk _ (by omega) (by omega)
  have hs0 : sumP nafs ⟨P₀, hP₀⟩ ⟨P₁, hP₁⟩ i.val = 0 := by
    simp only [sumP, Msm.acc, hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega), hzero 3 (by omega),
      zpow_zero, mul_one, toP_one]
  step as ⟨e, he⟩
  step as ⟨acc, hacc⟩
  step with msm_loop_spec nafs t0 t1 ⟨P₀, hP₀⟩ ⟨P₁, hP₁⟩ hd ht0 ht1 i hi acc (hs0 ▸ hacc) as ⟨r, hr⟩
  have hb : wordsNat base.val = wordsNat (base.val.take 2) + 2 ^ 128 * wordsNat (base.val.drop 2) := by
    conv_lhs => rw [← List.take_append_drop 2 base.val]
    rw [rind.spec.rsa.wordsNat_append, List.length_take, show min 2 base.val.length = 2 by
      have : base.val.length = 4 := base.property
      omega]
  have hsum : ofPoint (sumP nafs ⟨P₀, hP₀⟩ ⟨P₁, hP₁⟩ 0) =
      edMul (edMul (edPow edB (wordsNat base.val)) (edPow P₀ (wordsNat (scalars.val[0]!).val)))
        (edPow P₁ (wordsNat (scalars.val[1]!).val)) := by
    rw [sumP, ofPoint_toP]
    simp only [Msm.acc, List.drop_zero, h0v, h1v, h2v, h3v, zpow_natCast, ← pow_mul, ← pow_add, ← hb,
      EdG.mul_val, EdG.pow_val, gB]
  rw [← hsum]
  clear hsum hb hs0 hzero
  step as ⟨s0, b0, hs0, _, hb0⟩
  step with to_words_spec _ hr.x as ⟨w0, hw0⟩
  have l0 : w0.val.length = 4 := w0.property
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have e0 : (b0 s2).val = w0.val ++ res.val.drop 4 := by
    rw [hb0, hs2, hs1, Array.val_to_slice]
    have := setSlice!_append [] (res.val.take 4) (res.val.drop 4) w0.val (by simp [hresl, l0])
    simpa using this
  step as ⟨s3, b1, hs3, _, hb1⟩
  step with to_words_spec _ hr.y as ⟨w1, hw1⟩
  have l1 : w1.val.length = 4 := w1.property
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  have e1 : (b1 s5).val = w0.val ++ w1.val ++ res.val.drop 8 := by
    rw [hb1, e0, hs5, hs4, Array.val_to_slice]
    have := setSlice!_append w0.val ((res.val.drop 4).take 4) (res.val.drop 8) w1.val (by simp [hresl, l1])
    rw [show res.val.drop 8 = (res.val.drop 4).drop 4 by rw [List.drop_drop], List.append_assoc,
      List.take_append_drop, List.drop_drop] at this
    simpa [l0] using this
  step as ⟨s6, b2, hs6, _, hb2⟩
  step with to_words_spec _ hr.z as ⟨w2, hw2⟩
  have l2 : w2.val.length = 4 := w2.property
  step as ⟨s7, hs7⟩
  step as ⟨s8, hs8⟩
  have e2 : (b2 s8).val = w0.val ++ (w1.val ++ w2.val) := by
    rw [hb2, e1, hs8, hs7, Array.val_to_slice]
    have := setSlice!_append (w0.val ++ w1.val) (res.val.drop 8) [] w2.val (by simp [hresl, l2])
    simpa [l0, l1] using this
  rw [e2]
  apply projective_of_isProj hr
  · rw [List.take_left' l0, hw0]
  · rw [List.drop_left' l0, List.take_left' l1, hw1]
  · rw [show 8 = 4 + 4 by rfl, ← List.drop_drop, List.drop_left' l0, List.drop_left' l1,
      List.take_of_length_le l2.le, hw2]

end rind.portable.edwards
