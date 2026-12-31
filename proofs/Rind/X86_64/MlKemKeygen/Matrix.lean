module
public import Rind.X86_64.MlKemSample
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-! # K-PKE key generation matrix and sampling helpers -/

namespace rind.x86_64

namespace MlKemKeygen

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample
open MlKemTail (matMsg)

/-! ## `t̂ = Â ∘ ŝ + ê` -/

/-- The inner loop of `Coeffs::mul_add`: each coefficient's sum, wrapping. -/
theorem mul_add_inner_spec (a row : Poly)
    (hb : ∀ p < 256, -32768 ≤ (row.val[p]!).val + (a.val[p]!).val ∧ (row.val[p]!).val + (a.val[p]!).val ≤ 32767)
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = 256) :
    mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0 it a row ⦃ r =>
      ∀ p < 256, (r.val[p]!).val = (row.val[p]!).val + (a.val[p]!).val ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0
  apply WP.spec_mono (range_loop 256 (fun c (s : Poly) =>
    ∀ p < 256, (s.val[p]!).val = if p < c then (row.val[p]!).val + (a.val[p]!).val else (row.val[p]!).val)
    _ ?_ it row he (by omega) (fun p hp => by simp [hs]))
  · intro r hr p hp
    rw [hr p hp, MlKemPoly.ite_pos hp]
  · intro it s he hs hinv
    simp only
    unfold mid.mlkem.CoeffsMNtt.mul_add_loop0_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨a2, ha2⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, fun p hp => ?_⟩
      rw [ha2, MlKemPoly.array_set_getElem! _ _ _ _ (by omega)]
      split_ifs with h1 h2 h2
      · subst h1
        rw [hz, core.num.I16.wrapping_add_val_eq, hx, hy, ← getElem!_pos, ← getElem!_pos]
        have := hinv it.start.val hp
        rw [MlKemPoly.ite_neg (by omega)] at this
        rw [this]
        exact bmod16 _ (hb _ hp).1 (hb _ hp).2
      · omega
      · rw [hinv p hp, MlKemPoly.ite_pos (by omega)]
      · rw [hinv p hp, MlKemPoly.ite_neg (by omega)]
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = 256 := by omega
      rw [this] at hinv
      exact hinv

/-- The loop of `Coeffs::mul_add`: row `i` gains the scalar product of the
matrix's row `i` and `s`, given `s`'s mulcache. -/
theorem mul_add_loop_spec (hv : Simd) (ps : ParameterSet) {Enc : Type}
    (vec : mid.mlkem.Vector (Vec ps) (Cache ps) Enc)
    (h1 : IsArray vec.FixedArraySelfMlkemPolyInst) (h2 : IsArray vec.FixedArraySelf_MulCacheMlkemMulCacheInst)
    (mat : mid.mlkem.FixedArray (Mat ps) Poly)
    (a : Slice Poly) (ha : a.length = (k ps : ℕ) * k ps) (s : Vec ps)
    (sc : Cache ps) (A : ℕ → ℕ → Polynomial) (S E : ℕ → Polynomial)
    (hA : ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), NHolds (-4096) 4096 (a.val[(k ps : ℕ) * i + j]!).val (A i j))
    (hs : ∀ j < (k ps : ℕ), NCongr (s.val[j]!).val (S j)) (hc : ∀ j < (k ps : ℕ), CacheHolds (sc.val[j]!).val (S j))
    (rows0 : Slice Poly) (hl0 : rows0.length = k ps) (he0 : NVHolds (-23594) 23594 (k ps) rows0.val E)
    (term : mid.mlkem.Coeffs Poly mid.mlkem.Ntt)
    (it : core.ops.range.Range Usize) (hst : it.start.val = 0) (hen : it.end.val = k ps) :
    mid.mlkem.CoeffsMNtt.mul_add_loop0 mat vec it (s, ()) (sc, ()) term a (kU ps) rows0 ⦃ r =>
      r.length = k ps ∧ ∀ i < (k ps : ℕ), NCongr (r.val[i]!).val (dot (k ps) (A i) S + E i) ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.mul_add_loop0
  have hkU : (kU ps).val = k ps := kU_val ps
  have hk4 := kU_le ps
  apply range_loop' (k ps) (fun i (x : mid.mlkem.Coeffs Poly mid.mlkem.Ntt × Slice Poly) =>
      x.2.length = k ps ∧ (∀ j < i, NCongr (x.2.val[j]!).val (dot (k ps) (A j) S + E j)) ∧
        ∀ j, i ≤ j → x.2.val[j]! = rows0.val[j]!) _ _ ?_ it (term, rows0) hen (by omega)
    ⟨hl0, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  rintro it ⟨t, rows⟩ he hs' ⟨hl, hdone, hrest⟩
  simp only at hl hdone hrest ⊢
  unfold mid.mlkem.CoeffsMNtt.mul_add_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst1⟩ := ho
    obtain ⟨t0, pd⟩ := t
    simp only [h1.as_ref, h2.as_ref]
    have hbound := mul_succ_le (k ps) it.start.val (k ps) (by omega)
    have hmul : it.start.val * (kU ps).val ≤ 12 := by
      rw [hkU]
      have := Nat.mul_le_mul (show it.start.val ≤ 3 by omega) (show (k ps : ℕ) ≤ 4 by omega)
      omega
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = (k ps : ℕ) * it.start.val := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = (k ps : ℕ) * it.start.val + k ps := by rw [hi2, hi1v, hkU]
    step as ⟨sl, hsl1, hsl2⟩
    step as ⟨s1, hs1⟩
    step as ⟨s2, hs2⟩
    have hsl : sl.length = k ps := by rw [hsl2, hi2v, hi1v]; omega
    have hsv : ∀ j < (k ps : ℕ), sl.val[j]! = a.val[(k ps : ℕ) * it.start.val + j]! := by
      intro j hj
      have ha' : a.val.length = (k ps : ℕ) * k ps := ha
      rw [hsl1, List.getElem!_slice _ _ _ _ ⟨by rw [hi2v]; omega, by rw [hi1v, hi2v]; omega⟩, hi1v]
    step with basemul_spec hv (k ps) (rank_k ps) t0 sl s1 s2 (A it.start.val) S hsl
        (by rw [array_length s1 s hs1, kU_val]) (by rw [array_length s2 sc hs2, kU_val])
        (fun j hj => by rw [hsv j hj]; exact hA _ (by omega) j hj)
        (fun j hj p hp => by rw [hs1]; exact hs j hj p hp) (by rw [hs2]; exact hc) as ⟨a2, ha2⟩
    step with poly_tomont_spec hv a2 (dot (k ps) (A it.start.val) S) ha2 as ⟨a3, ha3⟩
    step as ⟨row, back, hrow, hback⟩
    have hrow' : row = rows0.val[it.start.val]! := by
      rw [hrow, ← getElem!_pos, hrest _ le_rfl]
    rw [N_eq]
    step with mul_add_inner_spec a3 row (fun p hp => by
        obtain ⟨x1, x2, -⟩ := ha3 p hp
        obtain ⟨y1, y2, -⟩ := he0 it.start.val (by omega) p hp
        rw [hrow']
        constructor <;> omega)
      { start := 0#usize, «end» := 256#usize } rfl rfl as ⟨row1, hrow1⟩
    refine ⟨by rw [he1]; exact he, hst1, by omega, ?_, ?_, ?_⟩
    · rw [hback, set_length]; exact hl
    · intro j hj
      rw [hback]
      by_cases hji : j = it.start.val
      · subst hji
        rw [set_getElem!_self _ _ _ (by omega)]
        intro p hp
        rw [hrow1 p hp, add_get _ _ _ (lay_lt p hp), ← (ha3 p hp).2.2, hrow', ← (he0 _ (by omega) p hp).2.2]
        push_cast
        ring
      · rw [set_getElem!_ne _ _ _ _ hji]
        exact hdone j (by omega)
    · intro j hj
      rw [hback, set_getElem!_ne _ _ _ _ (by omega)]
      exact hrest j (by omega)
  · obtain ⟨rfl, hst1⟩ := ho
    apply (WP.spec_ok _).2
    have : it.start.val = k ps := by omega
    rw [this] at hdone
    exact ⟨hl, hdone⟩

/-- `Coeffs::mul_add`: row `i` is the scalar product of the matrix's row `i`
and `s`, plus `e`'s polynomial `i`, reduced into `[0, q)`, for a matrix of
coefficients at most `2 ^ 12` in magnitude and `e` an NTT's output. -/
theorem mul_add_spec (hv : Simd) (ps : ParameterSet) {Enc : Type}
    (vec : mid.mlkem.Vector (Vec ps) (Cache ps) Enc)
    (h1 : IsArray vec.FixedArraySelfMlkemPolyInst) (h2 : IsArray vec.FixedArraySelf_MulCacheMlkemMulCacheInst)
    (mat : mid.mlkem.FixedArray (Mat ps) Poly) (hm : IsArray mat)
    (a : Mat ps) (s e : Vec ps) (A : ℕ → ℕ → Polynomial)
    (S E : ℕ → Polynomial)
    (hA : ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), NHolds (-4096) 4096 (a.val[(k ps : ℕ) * i + j]!).val (A i j))
    (hs : ∀ j < (k ps : ℕ), NCongr (s.val[j]!).val (S j)) (he : NVHolds (-23594) 23594 (k ps) e.val E) :
    mid.mlkem.CoeffsMNtt.mul_add mat vec (a, ()) (s, ()) (e, ()) ⦃ r =>
      NVHolds 0 3328 (k ps) r.1.val (fun i => dot (k ps) (A i) S + E i) ⦄ := by
  have hkU : (kU ps).val = k ps := kU_val ps
  unfold mid.mlkem.CoeffsMNtt.mul_add mid.mlkem.Coeffs.Insts.CoreCloneClone.clone
  simp only [h1.clone, hm.as_ref, h1.as_mut, zero1_eq, bind_ok]
  refine spec_bind_ok (e, ()) _ _ ?_
  refine WP.spec_bind (mul_cache_spec hv vec h1 h2 s S (fun j hj => hs j (by rw [← hkU]; exact hj))) ?_
  rintro ⟨sc, ⟨⟩⟩ hsc
  apply spec_bind_ok
  step as ⟨sl, hsl⟩
  have hal : sl.length = (k ps : ℕ) * k ps := by rw [array_length sl a hsl, kkU_val]
  have hk : mid.mlkem.rank (Slice.len sl) = ok (kU ps) := by
    have : Slice.len sl = kkU ps := UScalar.eq_of_val_eq (by rw [Slice.len_val, hal, kkU_val])
    rw [this, rank_eq]
  rw [hk]
  apply spec_bind_ok
  step as ⟨rows, back, hrv, hrl, hback⟩
  refine WP.spec_bind (mul_add_loop_spec hv ps vec h1 h2 mat sl hal s sc A S E (by rw [hsl]; exact hA) hs
      (fun j hj => hsc j (by rw [hkU]; exact hj)) rows (by rw [hrl, hkU])
      (by rw [hrv]; exact he) _ { start := 0#usize, «end» := kU ps } rfl hkU) ?_
  rintro rows1 ⟨hl1, hq1⟩
  apply WP.spec_mono (nreduce_in_place_spec hv _ h1 _ (back rows1) (fun i => dot (k ps) (A i) S + E i)
    (fun i hi => by rw [hback _ (by rw [hl1, hkU])]; exact hq1 i (by rw [← hkU]; exact hi)))
  intro r hr i hi
  exact hr i (by rw [hkU]; exact hi)

/-! ## The transpose -/

/-- The position whose polynomial lands at `p` of a `K` by `K` matrix once the
entries in its first `i` rows and columns are transposed, and those of row
`i` and column `i` before the `j`th. -/
def trPos (K i j p : ℕ) : ℕ :=
  if (p / K < i ∧ p % K < i) ∨ (p / K = i ∧ p % K < j) ∨ (p % K = i ∧ p / K < j) then K * (p % K) + p / K
  else p

theorem trPos_swap (K i j p : ℕ) (hK : Rank K) (hj : j < i) (hi : i < K) (hp : p < K * K) :
    trPos K i (j + 1) p =
      if p = K * i + j then trPos K i j (K * j + i) else if p = K * j + i then trPos K i j (K * i + j)
      else trPos K i j p := by
  rcases hK with rfl | rfl | rfl <;> unfold trPos <;> split_ifs <;> omega

theorem trPos_next (K i p : ℕ) (hK : Rank K) (hp : p < K * K) : trPos K i i p = trPos K (i + 1) 0 p := by
  rcases hK with rfl | rfl | rfl <;> unfold trPos <;> split_ifs <;> omega

theorem trPos_done (K i j : ℕ) (hK : Rank K) (hi : i < K) (hj : j < K) :
    trPos K K 0 (K * i + j) = K * j + i := by
  rcases hK with rfl | rfl | rfl <;> unfold trPos <;> split_ifs <;> omega

/-- The inner loop of `Coeffs::transpose`: row `i`'s entries before the
diagonal trade places with column `i`'s. -/
theorem transpose_inner_spec (orig : List Poly) (K : Usize) (n : ℕ) (hn : K.val = n) (hR : Rank n) (i : Usize)
    (hi : i.val < n) (polys : Slice Poly) (hl : polys.length = n * n)
    (h : ∀ p < n * n, polys.val[p]! = orig[trPos n i.val 0 p]!)
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = i.val) :
    mid.mlkem.CoeffsMNtt.transpose_loop0_loop0 it polys K i ⦃ r =>
      r.length = n * n ∧ ∀ p < n * n, r.val[p]! = orig[trPos n i.val i.val p]! ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.transpose_loop0_loop0
  apply range_loop i.val (fun j (s : Slice Poly) => s.length = n * n ∧ ∀ p < n * n, s.val[p]! = orig[trPos n i.val j p]!)
    _ ?_ it polys he (by omega) (by rw [hs]; exact ⟨hl, h⟩)
  intro it s he hs' ⟨hsl, hinv⟩
  simp only
  unfold mid.mlkem.CoeffsMNtt.transpose_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    have hb1 : i.val * K.val ≤ 16 := by rw [hn]; rcases hR with rfl | rfl | rfl <;> omega
    have hb2 : it.start.val * K.val ≤ 16 := by rw [hn]; rcases hR with rfl | rfl | rfl <;> omega
    have hb3 : n * i.val + n ≤ n * n := by rcases hR with rfl | rfl | rfl <;> omega
    have hb4 : n * it.start.val + n ≤ n * n := by rcases hR with rfl | rfl | rfl <;> omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have ha : i2.val = n * i.val + it.start.val := by rw [hi2, hi1, hn, Nat.mul_comm]
    have hb : i4.val = n * it.start.val + i.val := by rw [hi4, hi3, hn, Nat.mul_comm]
    step with core.slice.Slice.swap_spec s i2 i4 (by scalar_tac) (by scalar_tac) as ⟨s', hl', hsa, hsb, hso⟩
    refine ⟨by rw [he1]; exact he, hst, by omega, by rw [hl']; exact hsl, fun p hp => ?_⟩
    rw [hst, trPos_swap n i.val it.start.val p hR (by omega) hi hp]
    by_cases hpa : p = n * i.val + it.start.val
    · rw [MlKemPoly.ite_pos hpa, ← hinv _ (by omega), ← hb, ← hsa, hpa, ← ha]
    · rw [MlKemPoly.ite_neg hpa]
      by_cases hpb : p = n * it.start.val + i.val
      · rw [MlKemPoly.ite_pos hpb, ← hinv _ (by omega), ← ha, ← hsb, hpb, ← hb]
      · rw [MlKemPoly.ite_neg hpb, hso p (by omega) (by omega), hinv p hp]
  · obtain ⟨rfl, hst⟩ := ho
    apply (WP.spec_ok _).2
    have : it.start.val = i.val := by omega
    rw [this] at hinv
    exact ⟨hsl, hinv⟩

/-- `Coeffs::transpose` of a set's matrix: the polynomial at row `i` and
column `j` moves to row `j` and column `i`. -/
theorem transpose_spec (ps : ParameterSet) (mat : mid.mlkem.FixedArray (Mat ps) Poly) (hm : IsArray mat)
    (a : Mat ps) :
    mid.mlkem.CoeffsMNtt.transpose mat (a, ()) ⦃ r =>
      ∀ i < (k ps : ℕ), ∀ j < (k ps : ℕ), r.1.val[(k ps : ℕ) * i + j]! = a.val[(k ps : ℕ) * j + i]! ⦄ := by
  have hkU : (kU ps).val = k ps := kU_val ps
  have hR := rank_k ps
  unfold mid.mlkem.CoeffsMNtt.transpose
  simp only [hm.as_mut]
  step as ⟨polys, back, hpv, hpl, hback⟩
  have hpl' : polys.length = (k ps : ℕ) * k ps := by rw [hpl, kkU_val]
  have hk : mid.mlkem.rank (Slice.len polys) = ok (kU ps) := by
    have : Slice.len polys = kkU ps := UScalar.eq_of_val_eq (by rw [Slice.len_val, hpl', kkU_val])
    rw [this, rank_eq]
  rw [hk]
  apply spec_bind_ok
  unfold mid.mlkem.CoeffsMNtt.transpose_loop0
  refine WP.spec_bind (range_loop (k ps) (fun i (s : Slice Poly) => s.length = (k ps : ℕ) * k ps ∧
      ∀ p < (k ps : ℕ) * k ps, s.val[p]! = a.val[trPos (k ps) i 0 p]!) _ ?_ { start := 0#usize, «end» := kU ps }
      polys hkU (by simp) ⟨hpl', fun p hp => by rw [hpv]; simp [trPos]⟩) ?_
  · intro it s he hs' ⟨hsl, hinv⟩
    simp only
    unfold mid.mlkem.CoeffsMNtt.transpose_loop0.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with transpose_inner_spec a.val (kU ps) (k ps) hkU hR it.start (by omega) s hsl hinv
          { start := 0#usize, «end» := it.start } rfl rfl as ⟨s1, hl1, hq1⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, hl1, fun p hp => ?_⟩
      rw [hq1 p hp, trPos_next _ _ _ hR hp, hst]
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = k ps := by omega
      rw [this] at hinv
      exact ⟨hsl, hinv⟩
  · rintro r ⟨hl, hr⟩
    apply (WP.spec_ok _).2
    intro i hi j hj
    have hij := mul_succ_le (k ps) i (k ps) hi
    rw [hback _ (by rw [hl, kkU_val]), hr _ (by omega), trPos_done _ _ _ hR hi hj]

open scoped Spec.Notations

/-! ## `Coeffs::sample`, untransposed -/

/-- Polynomial `K i + j` of a `K` by `K` matrix is SHAKE128's on `ρ ‖ j ‖ i`. -/
theorem matMsg_untransposed (rho : List Byte) (K i j : ℕ) (hj : j < K) :
    matMsg rho false K (K * i + j) = rho ++ [(j : Byte), (i : Byte)] := by
  unfold matMsg
  have hK : 0 < K := by omega
  rw [show (K * i + j) / K = i by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add],
    show (K * i + j) % K = j by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]]
  rfl

/-- `Coeffs::sample` of a set's matrix: polynomial `k i + j` is FIPS 203's
`SampleNTT(ρ ‖ j ‖ i)`, the matrix's entry in row `i` and column `j`, given
that `SampleNTT` finishes on each. -/
theorem sample_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet)
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList)
    (hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.CoeffsMNtt.sample inst self rho false ⦃ r =>
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        NHolds 0 3328 (r.1.val[(k ps : ℕ) * i + j]!).val (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) ⦄ := by
  have hk := k_bounds ps
  have hK : 0 < (k ps : ℕ) := by omega
  have hdm (p : ℕ) : (k ps : ℕ) * (p / k ps) + p % k ps = p := Nat.div_add_mod p (k ps)
  have hmsg (p : ℕ) :
      matMsg (bv rho.val) false (k ps) p =
        (ρ ‖ #v[((p % k ps : ℕ) : Byte)] ‖ #v[((p / k ps : ℕ) : Byte)]).toList := by
    have := matMsg_untransposed (bv rho.val) (k ps) (p / k ps) (p % k ps) (Nat.mod_lt _ hK)
    rw [hdm p] at this
    rw [this, hρ, vappend_toList, vappend_toList, List.append_assoc]
    rfl
  have hdiv (p : ℕ) (hp : p < (k ps : ℕ) * k ps) : p / k ps < k ps := by
    rw [Nat.div_lt_iff_lt_mul hK]; exact hp
  apply WP.spec_mono (coeffs_sample_spec hv h ps inst hi self rho false
    (fun p => SampleNTT (ρ ‖ #v[((p % k ps : ℕ) : Byte)] ‖ #v[((p / k ps : ℕ) : Byte)]))
    (fun p hp out hs => sampled_holds _ (hH _ (hdiv p hp) _ (Nat.mod_lt _ hK)) out (by rw [← hmsg]; exact hs))
    (fun p hp => by rw [hmsg]; exact hH _ (hdiv p hp) _ (Nat.mod_lt _ hK)))
  intro r hr i hik j hjk
  have hij := mul_succ_le (k ps) i (k ps) hik
  have := hr ((k ps : ℕ) * i + j) (by omega)
  dsimp only at this
  have h1 : ((k ps : ℕ) * i + j) / k ps = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hjk, Nat.zero_add]
  have h2 : ((k ps : ℕ) * i + j) % k ps = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjk]
  rwa [h1, h2] at this

/-- `Coeffs::sample` of a set's matrix without a termination hypothesis: it
never fails, and if it returns, `SampleNTT` finishes on every entry. -/
theorem sample_dspec (hv : Simd) (h : RunsSha3) (ps : ParameterSet)
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList) :
    mid.mlkem.CoeffsMNtt.sample inst self rho false ⦃ _ =>
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList ⦄div := by
  have hk := k_bounds ps
  have hK : 0 < (k ps : ℕ) := by omega
  refine WP.dspec_mono (coeffs_sample_dspec hv h ps inst hi self rho false) ?_
  intro _ hr i hi' j hj'
  have hij := mul_succ_le (k ps) i (k ps) hi'
  have := hr ((k ps : ℕ) * i + j) (by omega)
  rw [matMsg_untransposed (bv rho.val) (k ps) i j hj', hρ] at this
  rwa [vappend_toList, vappend_toList, List.append_assoc]

end MlKemKeygen

end rind.x86_64
