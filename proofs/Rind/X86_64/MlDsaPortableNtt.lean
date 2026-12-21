module
public import Rind.X86_64.MlDsaPortable
public import Rind.S2nMlDsa
@[expose] public section

/-!
# Portable ML-DSA transforms

The same two loops implement FIPS 204 Algorithms 41 and 42. At each
iteration the unprocessed suffix of the specification's fold still has to
produce the target polynomial. Only the coefficients already written may
use the next layer's bound. The forward butterfly adds at most q − 1, the
inverse at most doubles the bound before the final Montgomery scaling.
-/

open Aeneas Aeneas.Std Result rind.x86_64.mldsa
open rind.spec.mldsa rind.spec.s2n.mldsa Fin.CommRing

namespace rind.x86_64.MlDsaPortable
open low.generic.mldsa_poly

/-- Entry zero is unused. Each remaining signed root includes the Montgomery factor. -/
theorem roots : ∀ k < 256, 0 < k →
    |(ZETAS.val[k]!).val| ≤ 8380416 ∧
    ((ZETAS.val[k]!).val : Zq) = 2 ^ 32 * zetas k := by
  unfold ZETAS
  decide +kernel

/-- The bound on a table entry suffices for every signed input, even on the last inverse layer. -/
theorem mul_spec (x z : I32) (v : Zq) (hz : |z.val| ≤ 8380416)
    (hv : (z.val : Zq) = 2 ^ 32 * v) :
    fqmul x z ⦃ t => |t.val| ≤ 8380416 ∧ (t.val : Zq) = x.val * v ⦄ := by
  have hx := i32_bounds x
  have h : |x.val * z.val| < 2 ^ 31 * 8380417 := by
    rw [abs_mul]
    calc
      _ ≤ 2147483648 * 8380416 :=
        mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) hz (abs_nonneg _) (by norm_num)
      _ < _ := by norm_num
  apply WP.spec_mono (fqmul_spec x z h)
  rintro t ⟨ht, hb⟩
  have e := (ofInt_eq_iff _ _).2 ht
  rw [ofInt_eq_cast, ofInt_eq_cast, Int.cast_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, hv] at e
  have hu : IsUnit ((2 : Zq) ^ 32) := ⟨⟨_, 8265825, by decide, by decide⟩, rfl⟩
  exact ⟨hb, hu.mul_right_cancel (by rw [e]; ring)⟩

/-- Bound after one layer, with the last inverse sum still fitting in an i32. -/
def grow (inv : Bool) (B : ℤ) : ℤ := if inv then 2 * B else B + 8380416

/-- A coefficient represents its residue within the specified bound. -/
def Rep (B : ℤ) (x : I32) (v : Zq) : Prop := |x.val| ≤ B ∧ (x.val : Zq) = v

theorem butterfly_spec (inv : Bool) (B : ℤ) (hB : 8380416 ≤ B) (hmax : 2 * B < 2147483648)
    (x y z : I32) (u v w : Zq) (hx : Rep B x u) (hy : Rep B y v)
    (hz : |z.val| ≤ 8380416) (hw : (z.val : Zq) = 2 ^ 32 * w) :
    butterfly x y z inv ⦃ r =>
      Rep (grow inv B) r.1 (if inv then u + v else u + w * v) ∧
      Rep (grow inv B) r.2 (if inv then -w * (u - v) else u - w * v) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx
  obtain ⟨hy, rfl⟩ := hy
  rw [abs_le] at hx hy
  unfold butterfly
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, grow]
  · step with mul_spec y z w hz hw as ⟨t, ht, he⟩
    rw [abs_le] at ht
    step as ⟨l, hl⟩
    step as ⟨r, hr⟩
    simp only [Rep, hl, hr, core.num.I32.wrapping_add_val_eq,
      core.num.I32.wrapping_sub_val_eq]
    rw [bmod32 _ (by omega) (by omega), bmod32 _ (by omega) (by omega),
      Int.cast_add, Int.cast_sub, he, mul_comm _ w]
    exact ⟨⟨abs_le.mpr ⟨by omega, by omega⟩, rfl⟩, ⟨abs_le.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  · step as ⟨l, hl⟩
    step as ⟨d, hd⟩
    have hd' : d.val = y.val - x.val := by
      rw [hd, core.num.I32.wrapping_sub_val_eq, bmod32 _ (by omega) (by omega)]
    step with mul_spec d z w hz hw as ⟨t, ht, he⟩
    simp only [Rep, hl, core.num.I32.wrapping_add_val_eq]
    rw [bmod32 _ (by omega) (by omega), Int.cast_add, he, hd', Int.cast_sub]
    exact ⟨⟨abs_le.mpr ⟨by omega, by omega⟩, rfl⟩, ⟨by omega, by ring⟩⟩

/-- The algorithm's butterfly, indexed by the unsigned root table. -/
def fly (inv : Bool) (k len : ℕ) : Poly → ℕ → Poly :=
  if inv then ibfly (-zetas k) len else bfly (zetas k) len

theorem fly_get (inv : Bool) (k len j p : ℕ) (g : Poly) (hj : j + len < 256) (hl : 0 < len) :
    (fly inv k len g j)[p]! =
      if p = j then (if inv then g[j]! + g[j + len]! else g[j]! + zetas k * g[j + len]!)
      else if p = j + len then
        (if inv then -zetas k * (g[j]! - g[j + len]!) else g[j]! - zetas k * g[j + len]!)
      else g[p]! := by
  cases inv
  · exact bfly_get _ _ _ _ _ hj hl
  · exact ibfly_get _ _ _ _ _ hj hl

/-- While processing a block both halves have advanced by the same offset. -/
def partialBound (inv : Bool) (B : ℤ) (start len j p : ℕ) : ℤ :=
  if p < j ∨ start + len ≤ p ∧ p < j + len then grow inv B else B

def Holds (a : Coeffs) (g : Poly) (bound : ℕ → ℤ) : Prop :=
  ∀ p < 256, Rep (bound p) (a.val[p]!) (g[p]!)

def prefixBound (inv : Bool) (B : ℤ) (start p : ℕ) : ℤ :=
  if p < start then grow inv B else B

/-- The inner loop implements the whole fold of one block. -/
theorem block_spec (inv : Bool) (B : ℤ) (hB : 8380416 ≤ B) (hmax : 2 * B < 2147483648)
    (k : ℕ) (hk : 0 < k) (hk' : k < 256) (z : I32) (hz : z = ZETAS.val[k]!)
    (len start : Usize) (hl : 0 < len.val) (hs : start.val + 2 * len.val ≤ 256)
    (a : Coeffs) (g : Poly) (ha : Holds a g (prefixBound inv B start.val)) :
    ntt_layer_loop0_loop0 a len inv z start start ⦃ r =>
      Holds r ((List.range' start.val len.val).foldl (fly inv k len.val) g)
        (prefixBound inv B (start.val + 2 * len.val)) ⦄ := by
  have hzeta := roots k hk' hk
  rw [← hz] at hzeta
  unfold ntt_layer_loop0_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.val)
    (fun x => start.val ≤ x.2.val ∧ x.2.val ≤ start.val + len.val ∧ ∃ w : Poly,
      Holds x.1 w (partialBound inv B start.val len.val x.2.val) ∧
      (List.range' x.2.val (start.val + len.val - x.2.val)).foldl (fly inv k len.val) w =
        (List.range' start.val len.val).foldl (fly inv k len.val) g)
  · rintro ⟨r, j⟩ ⟨hj, hj', w, hr, hw⟩
    simp only at hj hj' hr hw ⊢
    unfold ntt_layer_loop0_loop0.body
    step as ⟨e, he⟩
    split_ifs with hlt
    · have h : j.val < start.val + len.val := by scalar_tac
      have hji : j.val + len.val < 256 := by omega
      step as ⟨x, hx⟩
      step as ⟨i, hi⟩
      step as ⟨y, hy⟩
      have hxl : Rep B x (w[j.val]!) := by
        have := hr j.val (by omega)
        rw [partialBound, ite_eq_right (by omega), getElem!_pos r.val _ (by simp; omega), ← hx] at this
        exact this
      have hyl : Rep B y (w[j.val + len.val]!) := by
        have := hr i.val (by omega)
        rw [partialBound, ite_eq_right (by omega), getElem!_pos r.val _ (by simp; omega), ← hy, hi] at this
        exact this
      step with butterfly_spec inv B hB hmax x y z _ _ _ hxl hyl hzeta.1 hzeta.2 as ⟨lo, high, hlo, hhi⟩
      step as ⟨r1, hr1⟩
      step as ⟨r2, hr2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ⟨fly inv k len.val w j.val, ?_, ?_⟩, by omega⟩
      · intro p hp
        have hrl : r.val.length = 256 := r.property
        have hr1l : r1.val.length = 256 := r1.property
        rw [fly_get _ _ _ _ _ _ hji hl, hr2, Std.Array.set_val_eq,
          set_getElem! _ _ _ (by omega), hr1, Std.Array.set_val_eq, set_getElem! _ _ _ (by omega),
          hi, hj1]
        by_cases h1 : p = j.val
        · subst p
          rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, partialBound, ite_eq_left (by omega)]
          exact hlo
        by_cases h2 : p = j.val + len.val
        · subst p
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, partialBound, ite_eq_left (by omega)]
          exact hhi
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1)]
        have same : partialBound inv B start.val len.val (j.val + 1) p =
            partialBound inv B start.val len.val j.val p := by
          unfold partialBound
          split_ifs <;> first | rfl | omega
        rw [same]
        exact hr p hp
      · rw [show start.val + len.val - j.val = (start.val + len.val - j1.val) + 1 by omega,
          List.range'_succ, List.foldl_cons, ← hj1] at hw
        exact hw
    · have h : j.val = start.val + len.val := by scalar_tac
      rw [show start.val + len.val - j.val = 0 by omega, List.range'_zero, List.foldl_nil] at hw
      rw [WP.spec_ok, ← hw]
      intro p hp
      have same : prefixBound inv B (start.val + 2 * len.val) p =
          partialBound inv B start.val len.val j.val p := by
        unfold prefixBound partialBound
        split_ifs <;> first | rfl | omega
      rw [same]
      exact hr p hp
  · refine ⟨le_refl _, by simp, g, ?_, by simp⟩
    intro p hp
    have same : partialBound inv B start.val len.val start.val p = prefixBound inv B start.val p := by
      unfold partialBound prefixBound
      split_ifs <;> first | rfl | omega
    rw [same]
    exact ha p hp

/-- The loop's block number determines FIPS 204's running root counter. -/
def counter (inv : Bool) (blocks b : ℕ) : ℕ :=
  if inv then 2 * blocks - b else blocks - 1 + b

def rootIndex (inv : Bool) (blocks b : ℕ) : ℕ :=
  if inv then 2 * blocks - 1 - b else blocks + b

theorem index_spec (inv : Bool) (blocks b : Usize) (hb : b.val < blocks.val)
    (hm : blocks.val ≤ 128) :
    (if inv then do
      let i ← 2#usize * blocks
      let i1 ← i - 1#usize
      i1 - b
    else blocks + b) ⦃ k => k.val = rootIndex inv blocks.val b.val ⦄ := by
  cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, rootIndex]
  · step
    assumption
  · step
    step
    step
    omega

def doBlock (inv : Bool) (len : ℕ) : Poly × ℕ → ℕ → Poly × ℕ :=
  if inv then istep len else rind.spec.mldsa.step len

theorem block_eq (inv : Bool) (len blocks b start : ℕ) (hb : b < blocks) (g : Poly) :
    doBlock inv len (g, counter inv blocks b) start =
      ((List.range' start len).foldl (fly inv (rootIndex inv blocks b) len) g,
        counter inv blocks (b + 1)) := by
  cases inv <;> simp only [doBlock, counter, rootIndex, fly, istep, rind.spec.mldsa.step,
    Bool.false_eq_true, ↓reduceIte]
  · rw [show blocks - 1 + b + 1 = blocks + b by omega,
      show blocks - 1 + (b + 1) = blocks + b by omega]
  · rw [show 2 * blocks - b - 1 = 2 * blocks - 1 - b by omega,
      show 2 * blocks - (b + 1) = 2 * blocks - 1 - b by omega]

def stage (inv : Bool) (len : ℕ) (s : Poly × ℕ) : Poly × ℕ :=
  if inv then ilayer len s else layer len s

/-- Each block advances the prefix bound by twice the butterfly distance. -/
theorem layer_spec (inv : Bool) (blocks len : Usize) {a : Coeffs} {s : Poly × ℕ} {B : ℤ}
    (h : s.2 = counter inv blocks.val 0 ∧ Holds a s.1 (fun _ => B))
    (hB : 8380416 ≤ B ∧ 2 * B < 2147483648)
    (hw : 0 < len.val ∧ blocks.val ≤ 128 ∧ blocks.val * (2 * len.val) = 256) :
    ntt_layer a blocks len inv ⦃ r =>
      (stage inv len.val s).2 = counter inv blocks.val blocks.val ∧
      Holds r (stage inv len.val s).1 (fun _ => grow inv B) ⦄ := by
  obtain ⟨hc, ha⟩ := h
  obtain ⟨hB, hmax⟩ := hB
  obtain ⟨hl, hm, hw⟩ := hw
  have hw' : 2 * len.val ≤ 256 := by
    have hpos : 0 < blocks.val := by
      by_contra! h
      rw [show blocks.val = 0 by omega, zero_mul] at hw
      contradiction
    exact (Nat.le_mul_of_pos_left _ hpos).trans hw.le
  unfold ntt_layer ntt_layer_loop0
  apply loop.spec_decr_nat (fun x => blocks.val - x.2.val)
    (fun x => x.2.val ≤ blocks.val ∧ ∃ g : Poly,
      Holds x.1 g (prefixBound inv B (x.2.val * (2 * len.val))) ∧
      (List.range' (x.2.val * (2 * len.val)) (blocks.val - x.2.val) (2 * len.val)).foldl
        (doBlock inv len.val) (g, counter inv blocks.val x.2.val) = stage inv len.val s)
  · rintro ⟨r, b⟩ ⟨hb, g, hr, hfold⟩
    simp only at hb hr hfold ⊢
    unfold ntt_layer_loop0.body
    split
    · have h : b.val < blocks.val := by scalar_tac
      have hs : b.val * (2 * len.val) + 2 * len.val ≤ 256 := by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right _ h).trans hw.le
      step with index_spec inv blocks b h hm as ⟨k, hk⟩
      have hk0 : 0 < k.val ∧ k.val < 256 := by
        rw [hk, rootIndex]; split <;> omega
      step as ⟨z, hz⟩
      step as ⟨w, hw2⟩
      have hwv : w.val = 2 * len.val := hw2
      have hbw : b.val * w.val ≤ 256 := by rw [hwv]; omega
      step as ⟨start, hst⟩
      rw [hwv] at hst
      rw [← hst] at hr hs
      step with block_spec inv B hB hmax k.val hk0.1 hk0.2 z
        (by rw [hz]; exact (getElem!_pos _ _ _).symm) len start hl hs r g hr as ⟨r1, hr1⟩
      step as ⟨b1, hb1⟩
      rw [show blocks.val - b.val = (blocks.val - b1.val) + 1 by omega,
        List.range'_succ, List.foldl_cons, block_eq _ _ _ _ _ h, ← hk, ← hst, ← hb1] at hfold
      have he : b1.val * (2 * len.val) = start.val + 2 * len.val := by rw [hb1, Nat.succ_mul, hst]
      rw [he]
      exact ⟨by omega, ⟨_, hr1, hfold⟩, by omega⟩
    · have he : b.val = blocks.val := by scalar_tac
      rw [he, Nat.sub_self, List.range'_zero, List.foldl_nil] at hfold
      rw [he, hw] at hr
      rw [WP.spec_ok, ← hfold]
      refine ⟨rfl, fun p hp => ?_⟩
      simpa only [prefixBound, hp, ite_true] using hr p hp
  · refine ⟨by simp, s.1, ?_, ?_⟩
    · simpa [Holds, prefixBound] using ha
    · have hn : n / (2 * len.val) = blocks.val := by
        change 256 / (2 * len.val) = _
        rw [← hw, Nat.mul_div_cancel _ (by omega)]
      simp only [show (0#usize).val = 0 from rfl, zero_mul, Nat.sub_zero, ← hc, Prod.mk.eta]
      cases inv <;> simp only [stage, doBlock, Bool.false_eq_true, ↓reduceIte, ilayer, layer, hn]

/-- Read the signed coefficients in FIPS order, without the AVX2 permutation. -/
def natural (a : Coeffs) : Poly := poly fun i => (a.val[i]!).val

theorem natural_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (natural a)[i]! = ((a.val[i]!).val : Zq) := by
  rw [natural, poly_get _ _ hi, ofInt_eq_cast]

theorem initial (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) (m : ℕ) :
    (natural a, m).2 = m ∧ Holds a (natural a, m).1 (fun _ => 8380416) :=
  ⟨rfl, fun i hi => ⟨hb i hi, (natural_get a i hi).symm⟩⟩

/-- Algorithm 41, with the same output bound as the AVX2 wrapper. -/
theorem mldsa_ntt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    mldsa_ntt a ⦃ r => natural r = ntt (natural a) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  unfold mldsa_ntt
  have h0 := initial a hb 0
  apply WP.spec_bind (layer_spec false 1#usize 128#usize h0 (by decide) (by decide))
  intro r1 h1
  apply WP.spec_bind (layer_spec false 2#usize 64#usize h1 (by decide) (by decide))
  intro r2 h2
  apply WP.spec_bind (layer_spec false 4#usize 32#usize h2 (by decide) (by decide))
  intro r3 h3
  apply WP.spec_bind (layer_spec false 8#usize 16#usize h3 (by decide) (by decide))
  intro r4 h4
  apply WP.spec_bind (layer_spec false 16#usize 8#usize h4 (by decide) (by decide))
  intro r5 h5
  apply WP.spec_bind (layer_spec false 32#usize 4#usize h5 (by decide) (by decide))
  intro r6 h6
  apply WP.spec_bind (layer_spec false 64#usize 2#usize h6 (by decide) (by decide))
  intro r7 h7
  apply WP.spec_mono (layer_spec false 128#usize 1#usize h7 (by decide) (by decide))
  intro r8 h8
  refine ⟨?_, fun i hi => le_trans (h8.2 i hi).1 (by dsimp only; decide)⟩
  rw [ntt_eq_layers]
  simp only [List.foldl_cons, List.foldl_nil]
  simp only [stage, Bool.false_eq_true, ↓reduceIte, UScalar.ofNatCore_val_eq] at h8
  apply Vector.ext
  intro i hi
  rw [← getElem!_pos _ i hi, ← getElem!_pos _ i hi, natural_get _ i hi]
  exact (h8.2 i hi).2

/-- The last multiply includes the inverse transform's factor 1/256 and a Montgomery factor. -/
theorem scale_spec (a : Coeffs) :
    mldsa_intt_loop { start := 0#usize, «end» := 256#usize } a ⦃ r =>
      ∀ i < 256, Rep 8380416 (r.val[i]!) ((a.val[i]!).val * ((2 : Zq) ^ 32 * 8347681)) ⦄ := by
  unfold mldsa_intt_loop
  apply map_loop (fun _ x y => Rep 8380416 y (x.val * ((2 : Zq) ^ 32 * 8347681)))
  intro it g he hs
  unfold mldsa_intt_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hj : it.start.val < 256 := by omega
    step as ⟨x, hx⟩
    step with mul_spec x mldsa_intt.F ((2 : Zq) ^ 32 * 8347681)
      (by unfold mldsa_intt.F; decide) (by unfold mldsa_intt.F; decide) as ⟨t, ht, hv⟩
    step as ⟨r, hr⟩
    refine ⟨hj, by rw [he1]; exact he, hst, t, ⟨ht, ?_⟩, hr⟩
    rw [hv, hx, getElem!_pos g.val _ (by simp; omega)]
  · obtain ⟨rfl, -⟩ := ho
    simp only [WP.spec_ok, and_true]
    omega

/-- Algorithm 42 times 2^32, with the same output bound as the AVX2 wrapper. -/
theorem mldsa_intt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    mldsa_intt a ⦃ r =>
      (∀ i < 256, (natural r)[i]! = (2 : Zq) ^ 32 * (nttInv (natural a))[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold mldsa_intt
  have h0 := initial a hb 256
  apply WP.spec_bind (layer_spec true 128#usize 1#usize h0 (by decide) (by decide))
  intro r1 h1
  apply WP.spec_bind (layer_spec true 64#usize 2#usize h1 (by decide) (by decide))
  intro r2 h2
  apply WP.spec_bind (layer_spec true 32#usize 4#usize h2 (by decide) (by decide))
  intro r3 h3
  apply WP.spec_bind (layer_spec true 16#usize 8#usize h3 (by decide) (by decide))
  intro r4 h4
  apply WP.spec_bind (layer_spec true 8#usize 16#usize h4 (by decide) (by decide))
  intro r5 h5
  apply WP.spec_bind (layer_spec true 4#usize 32#usize h5 (by decide) (by decide))
  intro r6 h6
  apply WP.spec_bind (layer_spec true 2#usize 64#usize h6 (by decide) (by decide))
  intro r7 h7
  apply WP.spec_bind (layer_spec true 1#usize 128#usize h7 (by decide) (by decide))
  intro r8 h8
  apply WP.spec_mono (scale_spec r8)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).1⟩
  simp only [stage, ↓reduceIte, UScalar.ofNatCore_val_eq] at h8
  rw [nttInv_eq_layers]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [getElem!_pos (Vector.map _ _) i hi, Vector.getElem_map, ← getElem!_pos _ i hi,
    natural_get _ i hi, (hr i hi).2, (h8.2 i hi).2, mul_left_comm]

end rind.x86_64.MlDsaPortable
