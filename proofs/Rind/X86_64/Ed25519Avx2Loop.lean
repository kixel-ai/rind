module
public import Rind.X86_64.Ed25519Avx2Lanes
public import Rind.X86_64.Ed25519Avx2Table
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's table reads and digit additions

`low::x86_64::edwards25519_msm_avx2`'s `Cached::load` reads a static table
entry's lanes into a `Cached`: `load_table_spec` proves that for an entry
`Rind.X86_64.Ed25519Avx2Table` proves holds cached coordinates of a point,
the loaded vectors hold them too, every limb within `2p`'s. `Ext` and `Cach`
name a vector holding extended or cached coordinates of a point within the
bounds the point operations accept, and `add_digit_spec` and
`add_base_digit_spec` prove that adding a width-5 digit's multiple from a
runtime table, or a width-8 digit's from a static one, adds `[digit]Q`.
-/

namespace rind.x86_64.Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec Avx2Field Avx2Points Avx2Table
open rind.x86_64.Naf (nafVal nafDigit)

theorem val10_eq_limbsValue (l : Nat → Nat) : val10 l = limbsValue l := by
  simp [val10, limbsValue, Finset.sum_range_succ, limbOffset]

theorem v_spec (x : Std.Array U32 8#usize) :
    low.x86_64.edwards25519_msm_avx2.v x ⦃ r => r = ofLanes32x8 fun i => (x.val[i]!).bv ⦄ :=
  (WP.spec_ok _).2 rfl

attribute [local step] v_spec

/-- `Cached::load` of entry `e`: its vectors hold `e`'s lanes. -/
theorem load_spec (e : Std.Array (Std.Array U32 8#usize) 5#usize) :
    Cached.load e ⦃ r => ∀ k < 4, ∀ i < 10, limb (vecs r) k i = limbsOf (fun v ln => ((e.val[v]!).val[ln]!).val) k i ⦄ := by
  have hl : e.val.length = 5 := e.property
  unfold Cached.load
  step*
  intro k hk i hi
  simp only [limb, limbsOf]
  have hln := limbLane_lt hk i
  rcases (by omega : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4) with h | h | h | h | h <;>
    rw [h] <;> subst_vars <;>
    simp [vecs, L32, lane32x8_ofLanes32x8 _ hln, getElem!_pos, hl]

theorem pow_limbWidth_le (i : Nat) : 2 ^ limbWidth i ≤ 2 * pLimb i + 1 := by
  simp only [pLimb, limbWidth]
  split_ifs with h
  · subst h; norm_num
  · rcases Nat.mod_two_eq_zero_or_one i with h2 | h2 <;> rw [h2] <;> norm_num

/-- `Cached::load` of a table entry holding cached coordinates of `P` in limbs
within their widths. -/
theorem load_table_spec (T : Table) (j : Nat) (P : Point dF)
    (hT : (∀ k < 4, ∀ i < 10, limbsOf (lanesOf T j) k i < 2 ^ limbWidth i) ∧
      IsCached P (value T j 0) (value T j 1) (value T j 2) (value T j 3)) :
    Cached.load (T.val[j]!) ⦃ r => Bnd (vecs r) (fun _ i => 2 * pLimb i) ∧
      IsCached P (valOf (vecs r) 0) (valOf (vecs r) 1) (valOf (vecs r) 2) (valOf (vecs r) 3) ⦄ := by
  apply WP.spec_mono (load_spec _)
  intro r hr
  have e : ∀ k < 4, valOf (vecs r) k = (value T j k : Fp) := by
    intro k hk
    simp only [valOf, value]
    rw [val10_congr (hr k hk), val10_eq_limbsValue]
    rfl
  refine ⟨fun k hk i hi => ?_, ?_⟩
  · rw [hr k hk i hi]
    have := hT.1 k hk i hi
    have := pow_limbWidth_le i
    change limbsOf (lanesOf T j) k i ≤ 2 * pLimb i
    omega
  · rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
    exact hT.2

/-- `q` holds extended coordinates of `P`, every limb within `R`. -/
def Ext (q : Fe4) (P : Point dF) : Prop :=
  Bnd (vecs q) (fun _ i => R i) ∧ IsExtended P (valOf (vecs q) 0) (valOf (vecs q) 1) (valOf (vecs q) 2) (valOf (vecs q) 3)

/-- `c` holds cached coordinates of `P`, every limb within `2p`'s. -/
def Cach (c : Fe4) (P : Point dF) : Prop :=
  Bnd (vecs c) (fun _ i => 2 * pLimb i) ∧
    IsCached P (valOf (vecs c) 0) (valOf (vecs c) 1) (valOf (vecs c) 2) (valOf (vecs c) 3)

theorem add_cach_spec (q c : Fe4) (P Q : Point dF) (hq : Ext q P) (hc : Cach c Q) :
    Extended.add q c ⦃ r => Ext r (P + Q) ⦄ :=
  WP.spec_mono (add_point_spec q c hq.1 hc.1) fun _ hr => ⟨hr.1, hr.2 hq.2 hc.2⟩

theorem neg_cach_spec (c : Fe4) (Q : Point dF) (hc : Cach c Q) : Cached.neg c ⦃ r => Cach r (-Q) ⦄ :=
  WP.spec_mono (cached_neg_spec c hc.1) fun _ hr => ⟨hr.1, hr.2 hc.2⟩

/-- `add_digit` adds `[digit]Q`, for a width-5 form's digit and `table` holding
`Q`'s odd multiples. -/
theorem add_digit_spec (q : Extended) (table : Std.Array Cached 8#usize) (digit : I8) (P Q : Point dF)
    (hq : Ext q P) (ht : ∀ i < 8, Cach (table.val[i]!) ((2 * i + 1) • Q)) (hd : nafDigit 16 digit.val) :
    add_digit q table digit ⦃ r => Ext r (P + digit.val • Q) ⦄ := by
  have hl : table.val.length = 8 := table.property
  unfold add_digit
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  generalize hi2 : core.convert.num.FromUsizeU8.from i1 = i2
  have hi2v : i2.val = digit.val.natAbs / 2 := by
    rw [← hi2, core.convert.num.FromUsizeU8.from_val_eq, hi1, hi]
  have hlt : digit.val.natAbs < 16 := by rcases hd with h0 | ⟨_, h2, h3⟩ <;> omega
  step as ⟨entry, hentry⟩
  have he : entry = table.val[i2.val]! := by rw [hentry, getElem!_pos]
  split
  · rename_i hpos
    have hpos' : 0 < digit.val := by simpa using (IScalar.lt_equiv _ _).mp hpos
    have hodd : digit.val.natAbs % 2 = 1 := by rcases hd with h0 | ⟨h1, _, _⟩ <;> omega
    have hc := ht i2.val (by omega)
    rw [← he, show 2 * i2.val + 1 = digit.val.natAbs by omega] at hc
    apply WP.spec_mono (add_cach_spec q entry P _ hq hc)
    intro r hr
    rwa [← natCast_zsmul, show ((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr
  · rename_i hpos
    split
    · rename_i hneg
      have hneg' : digit.val < 0 := by simpa using (IScalar.lt_equiv _ _).mp hneg
      have hodd : digit.val.natAbs % 2 = 1 := by rcases hd with h0 | ⟨h1, _, _⟩ <;> omega
      have hc := ht i2.val (by omega)
      rw [← he, show 2 * i2.val + 1 = digit.val.natAbs by omega] at hc
      apply WP.spec_bind (neg_cach_spec entry _ hc); intro c hc'
      apply WP.spec_mono (add_cach_spec q c P _ hq hc')
      intro r hr
      rwa [← natCast_zsmul, ← neg_zsmul, show -((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr
    · rename_i hneg
      have h0 : digit.val = 0 := by
        have a := fun h' => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h'))
        have b := fun h' => hneg ((IScalar.lt_equiv _ _).mpr (by simpa using h'))
        simp at a b; omega
      simp only [WP.spec_ok, h0, zero_smul, add_zero]
      exact hq

/-- `add_base_digit` adds `[digit]Q`, for a width-8 form's digit and `T`
holding cached coordinates of `Q`'s odd multiples. -/
theorem add_base_digit_spec (q : Extended) (T : Table) (digit : I8) (P Q : Point dF) (hq : Ext q P)
    (hT : ∀ j < 64, (∀ k < 4, ∀ i < 10, limbsOf (lanesOf T j) k i < 2 ^ limbWidth i) ∧
      IsCached ((2 * j + 1) • Q) (value T j 0) (value T j 1) (value T j 2) (value T j 3))
    (hd : nafDigit 128 digit.val) :
    add_base_digit q T digit ⦃ r => Ext r (P + digit.val • Q) ⦄ := by
  have hl : T.val.length = 64 := T.property
  unfold add_base_digit
  split
  · rename_i he
    simp only [WP.spec_ok, he]
    simpa using hq
  · rename_i hne
    have hv : digit.val ≠ 0 := by
      intro h0
      exact hne ((IScalar.eq_equiv _ _).mpr (by rw [h0]; rfl))
    have hodd : digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 128 := by
      rcases hd with h0 | ⟨h1, h2, h3⟩
      · exact absurd h0 hv
      · omega
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    generalize hi2 : core.convert.num.FromUsizeU8.from i1 = i2
    have hi2v : i2.val = digit.val.natAbs / 2 := by
      rw [← hi2, core.convert.num.FromUsizeU8.from_val_eq, hi1, hi]
    step as ⟨a, ha⟩
    have hae : a = T.val[i2.val]! := by rw [ha, getElem!_pos]
    have hT' := hT i2.val (by omega)
    rw [show 2 * i2.val + 1 = digit.val.natAbs by omega] at hT'
    rw [hae]
    apply WP.spec_bind (load_table_spec T i2.val _ hT'); intro entry hentry
    split
    · rename_i hpos
      have hpos' : 0 < digit.val := by simpa using (IScalar.lt_equiv _ _).mp hpos
      apply WP.spec_mono (add_cach_spec q entry P _ hq hentry)
      intro r hr
      rwa [← natCast_zsmul, show ((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr
    · rename_i hpos
      have hneg' : digit.val < 0 := by
        have : ¬ 0 < digit.val := fun h' => hpos ((IScalar.lt_equiv _ _).mpr (by simpa using h'))
        omega
      apply WP.spec_bind (neg_cach_spec entry _ hentry); intro c hc'
      apply WP.spec_mono (add_cach_spec q c P _ hq hc')
      intro r hr
      rwa [← natCast_zsmul, ← neg_zsmul, show -((digit.val.natAbs : ℕ) : ℤ) = digit.val by omega] at hr

end rind.x86_64.Avx2Lanes
