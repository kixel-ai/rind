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
`odd_multiples_spec` proves the runtime tables hold `P, 3P, ..., 15P`, given
`Fe4::new`'s point, and `msm_loop_spec` that the loop keeps `q` holding the
sum `accP` the forms' digits from `i` up name, so it ends at the sum of all
four.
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

/-! ## Tables of odd multiples and the loop -/

theorem from_cach_spec (q : Fe4) (P : Point dF) (hq : Ext q P) : Cached.from q ⦃ r => Cach r P ⦄ :=
  WP.spec_mono (from_spec q hq.1) fun _ hr => ⟨hr.1, hr.2 hq.2⟩

theorem double_ext_spec (q : Fe4) (P : Point dF) (hq : Ext q P) : Extended.double q ⦃ r => Ext r (P + P) ⦄ :=
  WP.spec_mono (double_spec q hq.1) fun _ hr => ⟨hr.1, hr.2 hq.2⟩

theorem odd_smul_succ (P : Point dF) (k : Nat) : P + P + (2 * k + 1) • P = (2 * (k + 1) + 1) • P := by
  rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, add_nsmul P 2 (2 * k + 1), two_nsmul]

theorem odd_multiples_loop_spec (p2 : Extended) (P : Point dF) (hp2 : Ext p2 (P + P))
    (it : core.ops.range.Range Usize) (table : Std.Array Cached 8#usize) (hle : it.start.val ≤ 7)
    (hend : it.end.val = 7) (ht : ∀ i ≤ it.start.val, Cach (table.val[i]!) ((2 * i + 1) • P)) :
    odd_multiples_loop it p2 table ⦃ t => ∀ i < 8, Cach (t.val[i]!) ((2 * i + 1) • P) ⦄ := by
  unfold odd_multiples_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun y => y.1.start.val ≤ 7 ∧ y.1.end.val = 7 ∧
      ∀ i ≤ y.1.start.val, Cach (y.2.val[i]!) ((2 * i + 1) • P))
  · rintro ⟨it1, cur⟩ ⟨h1, h2, h4⟩
    simp only at h1 h2 h4 ⊢
    have hl : cur.val.length = 8 := cur.property
    unfold odd_multiples_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨c, hc⟩
      have hcc : Cach c ((2 * it1.start.val + 1) • P) := by
        rw [hc, ← getElem!_pos]; exact h4 _ (le_refl _)
      apply WP.spec_bind (add_cach_spec p2 c _ _ hp2 hcc); intro e he
      apply WP.spec_bind (from_cach_spec e _ he); intro c1 hc1
      step as ⟨i1, hi1⟩
      step as ⟨a, ha⟩
      refine ⟨by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      intro i hi
      rw [ha, Std.Array.set_val_eq]
      by_cases e1 : i = i1.val
      · subst e1
        have hs : (cur.val.set i1.val c1)[i1.val]! = c1 := by
          simp [hl, show i1.val < 8 by omega]
        rw [hs, hi1, ← odd_smul_succ]
        exact hc1
      · have hs : (cur.val.set i1.val c1)[i]! = cur.val[i]! := by
          simp [getElem!_def, Ne.symm e1]
        rw [hs]
        exact h4 i (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro i hi
      exact h4 i (by omega)
  · exact ⟨hle, hend, ht⟩

theorem odd_multiples_spec (point : Std.Array (Std.Array U64 4#usize) 4#usize) (P : Point dF)
    (hnew : Fe4.new point ⦃ f => Ext f P ⦄) :
    odd_multiples point ⦃ t => ∀ i < 8, Cach (t.val[i]!) ((2 * i + 1) • P) ⦄ := by
  unfold odd_multiples
  apply WP.spec_bind hnew; intro f hf
  apply WP.spec_bind (double_ext_spec f P hf); intro p2 hp2
  apply WP.spec_bind (from_cach_spec f P hf); intro c hc
  apply odd_multiples_loop_spec p2 P hp2 _ _ (by simp) (by simp)
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  simpa [Std.Array.repeat_val] using hc

/-- The sum the forms' digits from `i` up name, over the points. -/
noncomputable def accP (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (B0 B1 P0 P1 : Point dF) (i : Nat) :
    Point dF :=
  nafVal ((nafs.val[0]!).val.drop i) • B0 + nafVal ((nafs.val[1]!).val.drop i) • B1 +
    nafVal ((nafs.val[2]!).val.drop i) • P0 + nafVal ((nafs.val[3]!).val.drop i) • P1

theorem accP_step (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (B0 B1 P0 P1 : Point dF) (i : Nat)
    (hi : i < 257) :
    accP nafs B0 B1 P0 P1 i = accP nafs B0 B1 P0 P1 (i + 1) + accP nafs B0 B1 P0 P1 (i + 1) +
      (nafs.val[0]!.val[i]!).val • B0 + (nafs.val[1]!.val[i]!).val • B1 +
      (nafs.val[2]!.val[i]!).val • P0 + (nafs.val[3]!.val[i]!).val • P1 := by
  have hl : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  simp only [accP]
  rw [Naf.nafVal_drop _ i (by rw [hl]; exact hi), Naf.nafVal_drop _ i (by rw [hl]; exact hi),
    Naf.nafVal_drop _ i (by rw [hl]; exact hi), Naf.nafVal_drop _ i (by rw [hl]; exact hi)]
  simp only [add_smul, mul_smul, two_smul]
  abel

/-- The static tables' entries, as `add_base_digit_spec` reads them. -/
theorem base_table_hyp : ∀ j < 64, (∀ k < 4, ∀ i < 10,
      limbsOf (lanesOf BASE_ODD_MULTIPLES j) k i < 2 ^ limbWidth i) ∧
      IsCached ((2 * j + 1) • basePoint) (value BASE_ODD_MULTIPLES j 0) (value BASE_ODD_MULTIPLES j 1)
        (value BASE_ODD_MULTIPLES j 2) (value BASE_ODD_MULTIPLES j 3) :=
  fun j hj => base_odd_multiples_spec j hj

theorem base128_table_hyp : ∀ j < 64, (∀ k < 4, ∀ i < 10,
      limbsOf (lanesOf BASE128_ODD_MULTIPLES j) k i < 2 ^ limbWidth i) ∧
      IsCached ((2 * j + 1) • ((2 ^ 128 : Nat) • basePoint)) (value BASE128_ODD_MULTIPLES j 0)
        (value BASE128_ODD_MULTIPLES j 1) (value BASE128_ODD_MULTIPLES j 2) (value BASE128_ODD_MULTIPLES j 3) := by
  intro j hj
  rw [smul_smul, mul_comm]
  exact base128_odd_multiples_spec j hj

theorem msm_loop_spec (nafs : Std.Array (Std.Array I8 257#usize) 4#usize) (table0 table1 : Std.Array Cached 8#usize)
    (P0 P1 : Point dF)
    (hd : ∀ k < 4, ∀ j < 257, nafDigit (if k < 2 then 128 else 16) (nafs.val[k]!.val[j]!).val)
    (ht0 : ∀ i < 8, Cach (table0.val[i]!) ((2 * i + 1) • P0))
    (ht1 : ∀ i < 8, Cach (table1.val[i]!) ((2 * i + 1) • P1))
    (q : Extended) (i : Usize) (hi : i.val ≤ 257)
    (hq : Ext q (accP nafs basePoint ((2 ^ 128 : Nat) • basePoint) P0 P1 i.val)) :
    msm_loop nafs table0 table1 q i ⦃ r => Ext r (accP nafs basePoint ((2 ^ 128 : Nat) • basePoint) P0 P1 0) ⦄ := by
  unfold msm_loop
  have hnl : nafs.val.length = 4 := nafs.property
  have hl : ∀ k : ℕ, (nafs.val[k]! : Std.Array I8 257#usize).val.length = 257 :=
    fun k => (nafs.val[k]! : Std.Array I8 257#usize).property
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun y => y.2.val ≤ 257 ∧ Ext y.1 (accP nafs basePoint ((2 ^ 128 : Nat) • basePoint) P0 P1 y.2.val))
  · rintro ⟨q1, i1⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    unfold msm_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < i1.val := by simpa using hpos
      step as ⟨j, hj⟩
      rw [show i1.val = j.val + 1 by omega] at h2
      apply WP.spec_bind (double_ext_spec q1 _ h2); intro qa hqa
      step as ⟨a, ha⟩
      step as ⟨d0, hd0⟩
      have e0 : d0 = nafs.val[0]!.val[j.val]! := by rw [hd0, ← getElem!_pos, ha, ← getElem!_pos]
      apply WP.spec_bind (add_base_digit_spec qa _ d0 _ basePoint hqa base_table_hyp
        (by rw [e0]; exact hd 0 (by omega) j.val (by omega))); intro qb hqb
      step as ⟨a1, ha1⟩
      step as ⟨d1, hd1⟩
      have e1 : d1 = nafs.val[1]!.val[j.val]! := by rw [hd1, ← getElem!_pos, ha1, ← getElem!_pos]
      apply WP.spec_bind (add_base_digit_spec qb _ d1 _ _ hqb base128_table_hyp
        (by rw [e1]; exact hd 1 (by omega) j.val (by omega))); intro qc hqc
      step as ⟨a2, ha2⟩
      step as ⟨d2, hd2⟩
      have e2 : d2 = nafs.val[2]!.val[j.val]! := by rw [hd2, ← getElem!_pos, ha2, ← getElem!_pos]
      apply WP.spec_bind (add_digit_spec qc table0 d2 _ P0 hqc ht0
        (by rw [e2]; exact hd 2 (by omega) j.val (by omega))); intro qd hqd
      step as ⟨a3, ha3⟩
      step as ⟨d3, hd3⟩
      have e3 : d3 = nafs.val[3]!.val[j.val]! := by rw [hd3, ← getElem!_pos, ha3, ← getElem!_pos]
      apply WP.spec_bind (add_digit_spec qd table1 d3 _ P1 hqd ht1
        (by rw [e3]; exact hd 3 (by omega) j.val (by omega))); intro qe hqe
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_, by omega⟩
      rw [accP_step _ _ _ _ _ j.val (by omega)]
      rw [e0, e1, e2, e3] at hqe
      exact hqe
    · rename_i hz
      simp only [WP.spec_ok]
      have : i1.val = 0 := by
        have := fun h' => hz ((UScalar.lt_equiv _ _).mpr (by simpa using h'))
        simp at this; omega
      rw [this] at h2
      exact h2
  · exact ⟨hi, hq⟩

theorem val10_limbs (n : Nat) (h : n < 2 ^ 255) :
    val10 (fun i => n / 2 ^ limbOffset i % 2 ^ limbWidth i) = n := by
  have st : ∀ o w, n % 2 ^ (o + w) = n % 2 ^ o + 2 ^ o * (n / 2 ^ o % 2 ^ w) := by
    intro o w; rw [pow_add, Nat.mod_mul]
  have e := (Nat.mod_eq_of_lt h).symm
  rw [show 255 = 230 + 25 from rfl, st, show 230 = 204 + 26 from rfl, st, show 204 = 179 + 25 from rfl, st,
    show 179 = 153 + 26 from rfl, st, show 153 = 128 + 25 from rfl, st, show 128 = 102 + 26 from rfl, st,
    show 102 = 77 + 25 from rfl, st, show 77 = 51 + 26 from rfl, st, show 51 = 26 + 25 from rfl, st,
    show 26 = 0 + 26 from rfl, st] at e
  simp only [val10, limbOffset, limbWidth]
  norm_num at e ⊢
  omega

end rind.x86_64.Avx2Lanes
