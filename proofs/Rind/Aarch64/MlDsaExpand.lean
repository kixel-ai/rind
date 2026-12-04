import Rind.Aarch64.MlDsaBall
import Rind.MlDsaSample

/-!
# ML-DSA's `ExpandA` on aarch64

`expand_a` computes FIPS 204's `ExpandA` (Algorithm 32) whenever each
`RejNTTPoly` finishes within the bytes of SHAKE128 output a bound allows. rind
squeezes 840 bytes per lane, which s2n-bignum's rejection sampling reads
(`rejUniform_axiom`), then 168-byte blocks, which the portable loop reads, until
every lane has 256 coefficients; each keeps `accepted`'s first 256
(`rind.spec.mldsa.rejNTTLoop_take`).
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa rind.spec.s2n

namespace rind.aarch64

namespace MlDsaExpand

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall

/-! ## Candidates -/

/-- The coefficients `CoeffFromThreeBytes` accepts from `S`'s whole 3-byte
groups, as numbers. -/
abbrev accB (S : List Byte) : List ℕ := (accepted S).map Fin.val

/-- `accB` of bytes. -/
abbrev acc (l : List U8) : List ℕ := accB (bv l)

theorem leNat_cons3 (b0 b1 b2 : U8) (rest : List U8) :
    leNat (b0 :: b1 :: b2 :: rest) = b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest := by
  simp only [leNat, List.map_cons, Nat.ofDigits_cons]
  ring

theorem wordsOfNum_succ (w n x : ℕ) :
    wordsOfNum w (n + 1) x = x % 2 ^ w :: wordsOfNum w n (x / 2 ^ w) := by
  unfold wordsOfNum
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left fun i _ => ?_⟩
  rw [Nat.div_div_eq_div_mul, ← pow_add, show w + w * i = w * (i + 1) by ring]

/-- `CoeffFromThreeBytes` keeps the low 23 bits of three bytes when they are
below `q`. -/
theorem coeff_toList (b0 b1 b2 : U8) :
    (coeffFromThreeBytes b0.bv b1.bv b2.bv).toList.map Fin.val =
      if (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 < 8380417
      then [(b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23] else [] := by
  have h0 : b0.val < 256 := b0.hBounds
  have h1 : b1.val < 256 := b1.hBounds
  have h2 : b2.val < 256 := b2.hBounds
  have key : ∀ c, c = (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 →
      (if h : c < q then some (⟨c, h⟩ : Zq) else none).toList.map Fin.val =
        if (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 < 8380417
        then [(b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23] else [] := by
    intro c hc
    subst hc
    by_cases h : (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 < 8380417
    · rw [dite_eq_left (show _ < q from h), ite_eq_left h]
      rfl
    · rw [dite_eq_right (show ¬ _ < q from h), ite_eq_right h]
      rfl
  unfold coeffFromThreeBytes
  exact key _ (by simp only [UScalar.bv_toNat]; split_ifs <;> omega)

/-- The 24-bit words of whole 3-byte groups, each reduced modulo `2 ^ 23`,
that are below `q` are `acc`'s. -/
theorem filter_words (T : ℕ) : ∀ (l : List U8), l.length = 3 * T →
    ((wordsOfNum 24 T (leNat l)).map (· % 2 ^ 23)).filter (· < 8380417) = acc l := by
  induction T with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    simp [wordsOfNum, accepted, bv]
  | succ T ih =>
    intro l hl
    match l, hl with
    | b0 :: b1 :: b2 :: rest, hl =>
      have hr : rest.length = 3 * T := by simp at hl; omega
      have h0 : b0.val < 256 := b0.hBounds
      have h1 : b1.val < 256 := b1.hBounds
      have h2 : b2.val < 256 := b2.hBounds
      rw [wordsOfNum_succ, leNat_cons3,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) % 2 ^ 24 =
          b0.val + 256 * b1.val + 65536 * b2.val by omega,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) / 2 ^ 24 = leNat rest by omega,
        List.map_cons, List.filter_cons, ih rest hr]
      show _ = (accepted (b0.bv :: b1.bv :: b2.bv :: bv rest)).map Fin.val
      rw [accepted, List.map_append, coeff_toList]
      by_cases h : (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 < 8380417
      · rw [decide_eq_true h, ite_eq_left h]
        rfl
      · rw [decide_eq_false h, ite_eq_right h]
        rfl

/-- What s2n-bignum's rejection sampling keeps of whole 3-byte groups is
`acc`'s first 256. -/
theorem rejOut_eq (l : List U8) (hl : l.length % 3 = 0) : rejOut l = (acc l).take 256 := by
  unfold rejOut
  rw [filter_words _ l (by omega)]

/-! ## Filling a polynomial with candidates -/

/-- `r` holds the first `ctr` of `W`, all of them up to 256. -/
def Filled (W : List ℕ) (r : Coeffs) (ctr : ℕ) : Prop :=
  ctr = min 256 W.length ∧ ∀ k < ctr, (r.val[k]!).val = ((W[k]! : ℕ) : ℤ)

theorem filled_push (W : List ℕ) (r : Coeffs) (ctr : Usize) (x : ℕ) (v : I32) (hv : v.val = (x : ℤ))
    (h : Filled W r ctr.val) (hc : ctr.val < 256) :
    Filled (W ++ [x]) (r.set ctr v) (ctr.val + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hW : W.length = ctr.val := by omega
  have hr : r.val.length = 256 := r.property
  refine ⟨by simp; omega, fun k hk => ?_⟩
  rw [Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega)]
  by_cases hkc : ctr.val = k
  · rw [ite_eq_left hkc, hv, getElem!_pos (W ++ [x]) k (by simp; omega)]
    simp [List.getElem_append_right (show W.length ≤ k by omega), show k - W.length = 0 by omega]
  · rw [ite_eq_right hkc, h2 k (by omega), getElem!_pos W k (by omega), getElem!_pos (W ++ [x]) k (by simp; omega),
      List.getElem_append_left]

theorem filled_full (W K : List ℕ) (r : Coeffs) (ctr : ℕ) (h : Filled W r ctr) (hc : 256 ≤ ctr) :
    Filled (W ++ K) r ctr := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, fun k hk => ?_⟩
  rw [h2 k hk, getElem!_pos W k (by omega), getElem!_pos (W ++ K) k (by simp; omega),
    List.getElem_append_left]

theorem acc_append (A B : List U8) (hA : A.length % 3 = 0) : acc (A ++ B) = acc A ++ acc B := by
  simp only [acc, accB, bv, List.map_append]
  rw [accepted_append _ _ (by simpa using hA), List.map_append]

/-! ## The portable rejection loop -/

theorem q_eq : low.generic.mldsa_poly.Q = 8380417#i32 := by unfold low.generic.mldsa_poly.Q; rfl

theorem coeff_bits (b0 b1 b2 : BitVec 8) :
    ((b0.setWidth 32 ||| b1.setWidth 32 <<< 8) ||| b2.setWidth 32 <<< 16) &&& 8388607#32 =
      ((b2 ++ b1 ++ b0).extractLsb' 0 23).setWidth 32 := by
  bv_decide

theorem coeff_val (b0 b1 b2 : U8) (t : I32)
    (ht : t.bv = ((b2.bv ++ b1.bv ++ b0.bv).extractLsb' 0 23).setWidth 32) :
    t.val = (((b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 : ℕ) : ℤ) := by
  have h0 : b0.val < 256 := b0.hBounds
  have h1 : b1.val < 256 := b1.hBounds
  have h2 : b2.val < 256 := b2.hBounds
  have hn : t.bv.toNat = (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 := by
    rw [ht, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, toNat_append, toNat_append]
    simp only [UScalar.bv_toNat, Nat.shiftRight_zero]
    omega
  rw [i32_val_of_lt t (by omega), hn]

/-- Three more bytes of `l`. -/
theorem take_add3 (l : List U8) (i : ℕ) (h : i + 3 ≤ l.length) :
    l.take (i + 3) = l.take i ++ [l[i]!, l[i + 1]!, l[i + 2]!] := by
  rw [List.take_add]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  have hj3 : j < 3 := by simp at hj; omega
  rw [List.getElem_take, List.getElem_drop]
  interval_cases j <;> simp [
    show i < l.length by omega, show i + 1 < l.length by omega, show i + 2 < l.length by omega]

theorem acc_three (b0 b1 b2 : U8) :
    acc [b0, b1, b2] = if (b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23 < 8380417
      then [(b0.val + 256 * b1.val + 65536 * b2.val) % 2 ^ 23] else [] := by
  show (accepted [b0.bv, b1.bv, b2.bv]).map Fin.val = _
  rw [accepted, List.map_append, coeff_toList, accepted_short [] (by simp), List.map_nil, List.append_nil]

/-- The portable rejection loop adds `acc`'s candidates from byte `i` of `buf`
to `r`. -/
theorem rej_loop_spec (W : List ℕ) (buf : Slice U8) (hb : buf.length % 3 = 0) (hbm : buf.length ≤ 840)
    (r : Coeffs) (ctr i : Usize) (hi : i.val ≤ buf.length) (hi3 : i.val % 3 = 0)
    (hf : Filled (W ++ acc (buf.val.take i.val)) r ctr.val) :
    low.generic.mldsa_poly.mldsa_rej_uniform_vartime_loop r buf ctr i ⦃ res =>
      Filled (W ++ acc buf.val) res.2 res.1.val ⦄ := by
  have hbl : buf.val.length = buf.length := rfl
  unfold low.generic.mldsa_poly.mldsa_rej_uniform_vartime_loop
  refine loop_ghost (fun n (x : Coeffs × Usize × Usize) => n = x.2.2.val ∧ x.2.2.val ≤ buf.length ∧
      x.2.2.val % 3 = 0 ∧ Filled (W ++ acc (buf.val.take x.2.2.val)) x.1 x.2.1.val) _ _ buf.length ?_ i.val
    (r, ctr, i) ⟨rfl, hi, hi3, hf⟩
  rintro n ⟨r, ctr, i⟩ ⟨rfl, hi, hi3, hf⟩
  simp only at hi hi3 hf ⊢
  have hrl : r.val.length = 256 := r.property
  unfold low.generic.mldsa_poly.mldsa_rej_uniform_vartime_loop.body
  simp only [lift, bind_ok]
  split_ifs with hc
  · step as ⟨i2, hi2⟩
    simp only [Slice.len]
    split_ifs with h3
    · simp only [I32.Insts.CoreConvertFromU8.from, bind_ok]
      step*
      have hle : i2.val ≤ buf.length := by
        have : i2.val ≤ (↑buf : List U8).length := h3
        omega
      have hb0 : i4 = buf.val[i.val]! := by rw [i4_post, getElem!_pos buf.val i.val (by omega)]
      have hb1 : i7 = buf.val[i.val + 1]! := by
        rw [i7_post, getElem!_pos buf.val _ (by omega)]; simp [i6_post]
      have hb2 : i12 = buf.val[i.val + 2]! := by
        rw [i12_post, getElem!_pos buf.val _ (by omega)]; simp [i11_post]
      have htake : buf.val.take i2.val = buf.val.take i.val ++ [i4, i7, i12] := by
        rw [hi2, take_add3 _ _ (by omega), hb0, hb1, hb2]
      have hacc : acc (buf.val.take i2.val) = acc (buf.val.take i.val) ++ acc [i4, i7, i12] := by
        rw [htake, acc_append _ _ (by simp; omega)]
      set t := (BitVec.setWidth IScalarTy.I32.numBits i4.bv#iscalar ||| i9 ||| i14) &&& 8388607#i32 with ht
      have htb : t.bv = ((i12.bv ++ i7.bv ++ i4.bv).extractLsb' 0 23).setWidth 32 := by
        rw [← coeff_bits]
        have q9 : i9.bv = BitVec.setWidth 32 i7.bv <<< 8 := i9_post1
        have q14 : i14.bv = BitVec.setWidth 32 i12.bv <<< 16 := i14_post1
        show ((BitVec.setWidth 32 i4.bv ||| i9.bv) ||| i14.bv) &&& 8388607#32 = _
        rw [q9, q14]
      have htv := coeff_val i4 i7 i12 t htb
      have hc' : ctr.val < 256 := by
        have : ctr.val < (Array.to_slice r).len.val := hc
        simpa using this
      rw [acc_three] at hacc
      have hQv : low.generic.mldsa_poly.Q.val = 8380417 := by rw [q_eq]; rfl
      by_cases hq : (i4.val + 256 * i7.val + 65536 * i12.val) % 2 ^ 23 < 8380417
      · rw [ite_eq_left (show t < low.generic.mldsa_poly.Q by
          show t.val < low.generic.mldsa_poly.Q.val
          rw [hQv, htv]; omega)]
        rw [ite_eq_left hq] at hacc
        step as ⟨a, ha⟩
        step as ⟨c2, hc2⟩
        refine ⟨hle, by omega, ?_, by omega⟩
        rw [hacc, ← List.append_assoc, ha, hc2]
        exact filled_push _ _ _ _ _ htv hf hc'
      · rw [ite_eq_right (show ¬ t < low.generic.mldsa_poly.Q by
          show ¬ t.val < low.generic.mldsa_poly.Q.val
          rw [hQv, htv]; omega)]
        rw [ite_eq_right hq] at hacc
        simp only [bind_ok]
        show ok (ControlFlow.cont (r, ctr, i2)) ⦃ _ ⦄
        simp only [WP.spec_ok]
        refine ⟨hle, by omega, ?_, by omega⟩
        rw [hacc, List.append_nil]
        exact hf
    · simp only [WP.spec_ok]
      have hie : i.val = buf.length := by
        have : ¬ i2.val ≤ (↑buf : List U8).length := h3
        omega
      rw [hie, ← hbl, List.take_length] at hf
      exact hf
  · simp only [WP.spec_ok]
    have hc' : 256 ≤ ctr.val := by
      have : ¬ ctr.val < (Array.to_slice r).len.val := hc
      simp at this
      omega
    have hfull := filled_full _ (acc (buf.val.drop i.val)) _ _ hf hc'
    rwa [List.append_assoc, ← acc_append _ _ (by simp; omega), List.take_append_drop] at hfull

/-- `mldsa_rej_uniform_vartime` adds `buf`'s candidates to the ones of `W`
that `r` holds: through s2n-bignum's routine on a fresh polynomial and whole
24-byte blocks, through the portable loop otherwise. -/
theorem rej_uniform_spec (W : List ℕ) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (hb : buf.length % 3 = 0) (hbm : buf.length ≤ 840) (hf : Filled W r offset.val) :
    low.aarch64.mldsa.mldsa_rej_uniform_vartime r offset buf ⦃ res =>
      Filled (W ++ acc buf.val) res.2 res.1.val ⦄ := by
  have generic : low.generic.mldsa_poly.mldsa_rej_uniform_vartime r offset buf ⦃ res =>
      Filled (W ++ acc buf.val) res.2 res.1.val ⦄ := by
    apply rej_loop_spec W buf hb hbm r offset 0#usize (by simp) (by simp)
    simpa [acc, accB, accepted, bv] using hf
  unfold low.aarch64.mldsa.mldsa_rej_uniform_vartime
  split_ifs with h0
  · step as ⟨m, hm⟩
    split_ifs with hm24
    · have h24 : buf.length % 24 = 0 := by
        rw [hm] at hm24
        simpa [Slice.len] using hm24
      have hW : W = [] := by
        have h1 : offset.val = 0 := by rw [h0]; rfl
        have h2 := hf.1
        exact List.length_eq_zero_iff.mp (by omega)
      subst hW
      step with rejUniform_axiom r buf _ rej_uniform_table_eq h24 as ⟨c, r1, hc, hr1⟩
      step as ⟨c', hc'⟩
      rw [rejOut_eq _ (by omega)] at hc hr1
      have hcv : c'.val = c.val := by
        rw [hc', UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        have : c.val ≤ 256 := by simp at hc; omega
        scalar_tac
      refine ⟨by rw [hcv, hc]; simp, fun k hk => ?_⟩
      rw [hcv, hc] at hk
      have hk' : k < (acc buf.val).length := by simp only [List.length_take] at hk; omega
      rw [hr1 k hk, List.nil_append, getElem!_pos _ k hk, getElem!_pos _ k hk', List.getElem_take]
    · exact generic
  · exact generic

/-! ## Seeds -/

/-- `ExpandA`'s seed for the entry at `idx` of the matrix in row-major order,
`ρ ‖ IntegerToBytes(s, 1) ‖ IntegerToBytes(r, 1)` for `idx = r ℓ + s`. -/
def seed (rho : List Byte) (L idx : ℕ) : List Byte :=
  rho ++ [BitVec.ofNat 8 (idx % L), BitVec.ofNat 8 (idx / L)]

theorem cast_u8_bv (x : Usize) : (UScalar.cast .U8 x).bv = BitVec.ofNat 8 x.val := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, UScalar.cast_val_eq]
  simp

theorem cast_u8_bv' (x : Usize) : U8.bv (UScalar.cast .U8 x) = BitVec.ofNat 8 x.val := cast_u8_bv x

/-- A seed buffer with `ρ` copied in and the two index bytes set. -/
theorem seed_bytes (A R : List U8) (x y : U8) (hA : A.length = 34) (hR : R.length = 32) :
    bv (((A.setSlice! 0 R).set 32 x).set 33 y) = bv R ++ [x.bv, y.bv] := by
  apply List.ext_getElem (by simp [bv, hA, hR])
  intro j h1 h2
  have hj : j < 34 := by simp [bv, hA] at h1; omega
  simp only [bv, List.getElem_map, List.getElem_set]
  by_cases hj33 : j = 33
  · subst hj33
    simp [List.getElem_append_right, hR]
  by_cases hj32 : j = 32
  · subst hj32
    simp [List.getElem_append_right, hR]
  rw [ite_eq_right (Ne.symm hj33), ite_eq_right (Ne.symm hj32),
    List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩,
    List.getElem_append_left (by simp [hR]; omega)]
  simp

/-- The seeds loop writes lane `n`'s seed, for each lane with an entry. -/
theorem seeds_loop_spec (rho : Std.Array U8 32#usize) (l total done1 : Usize) (hl : 0 < l.val)
    (hd : done1.val < total.val) (htot : total.val ≤ 64) (iter : core.ops.range.Range Usize)
    (he : iter.end.val = 8) (hs : iter.start.val = 0) (seeds : Std.Array (Std.Array U8 34#usize) 8#usize) :
    mid.mldsa.expand_a_loop0_loop0 iter rho l total done1 seeds ⦃ r =>
      ∀ n < 8, done1.val + n < total.val → bv (r.val[n]!).val = seed (bv rho.val) l.val (done1.val + n) ⦄ := by
  unfold mid.mldsa.expand_a_loop0_loop0
  apply range_loop' (σ := Std.Array (Std.Array U8 34#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 34#usize) 8#usize) =>
      ∀ n < t, done1.val + n < total.val → bv (g.val[n]!).val = seed (bv rho.val) l.val (done1.val + n)) _ _ _
    iter seeds he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.expand_a_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step as ⟨i, hi⟩
    have hidx : (if i < total then ok i else total - 1#usize) ⦃ x =>
        x.val < total.val ∧ (i.val < total.val → x.val = i.val) ⦄ := by
      split_ifs with h
      · simp only [WP.spec_ok]
        exact ⟨h, by simp⟩
      · step as ⟨x, hx⟩
        exact ⟨by omega, fun h' => absurd h' h⟩
    apply WP.spec_bind hidx
    rintro index ⟨hix1, hix2⟩
    simp only [mid.mldsa.SEED_LEN]
    step*
    refine ⟨by rw [he1]; exact he', hst, by omega, fun n hn hnt => ?_⟩
    have hgl : g.val.length = 8 := g.property
    rw [index_mut_back3_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by
      rw [index_mut_back2_post, Std.Array.set_val_eq, List.length_set, index_mut_back_post,
        Std.Array.set_val_eq, List.length_set, hgl]; omega)]
    by_cases hn' : it.start.val = n
    · rw [ite_eq_left hn']
      subst hn'
      have hidx' : index.val = done1.val + it.start.val := by rw [hix2 (by omega), hi]
      have e2 : a2 = index_mut_back1 s2 := by
        rw [a2_post]; simp [index_mut_back_post]
      have e4 : a4 = a3 := by
        rw [a4_post]; simp [index_mut_back2_post]
      have hv : a5.val = ((a.val.setSlice! 0 rho.val).set 32 i2).set 33 i5 := by
        rw [a5_post, Std.Array.set_val_eq, e4, a3_post, Std.Array.set_val_eq, e2, s_post2, s2_post, s1_post]
        simp [i4_post]
      rw [hv, seed_bytes _ _ _ _ a.property rho.property, i2_post, i5_post, cast_u8_bv', cast_u8_bv',
        i1_post, i3_post, hidx']
      rfl
    · rw [ite_eq_right hn', index_mut_back2_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by
        rw [index_mut_back_post, Std.Array.set_val_eq, List.length_set, hgl]; omega), ite_eq_right hn',
        index_mut_back_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by rw [hgl]; omega),
        ite_eq_right hn']
      exact hinv n (by omega) hnt
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 8 := by omega
    rw [this] at hinv
    exact hinv

/-! ## `all_filled` -/

theorem n_eq : mid.mldsa.N = 256#usize := by unfold mid.mldsa.N; rfl

/-- `all_filled` checks that every count is at least 256. -/
theorem all_filled_spec (filled : Slice Usize) :
    mid.mldsa.all_filled filled ⦃ b => b = true ↔ ∀ n < filled.length, 256 ≤ (filled.val[n]!).val ⦄ := by
  unfold mid.mldsa.all_filled mid.mldsa.all_filled_loop
  have hfl : filled.val.length = filled.length := rfl
  apply range_loop' (σ := Bool) filled.length
    (fun t (b : Bool) => b = true ↔ ∀ n < t, 256 ≤ (filled.val[n]!).val) _ _ _
    { start := 0#usize, «end» := filled.len } true (by simp) (by simp) (by simp)
  rintro it b he' hs' hinv
  unfold mid.mldsa.all_filled_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step as ⟨x, hx⟩
    have hxv : x.val = (filled.val[it.start.val]!).val := by
      rw [hx, getElem!_pos filled.val _ (by omega)]
    rw [n_eq]
    split_ifs with hn
    · simp only [WP.spec_ok]
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_forall, not_le]
      exact ⟨it.start.val, by omega, by have : x.val < 256 := hn; omega⟩
    · simp only [WP.spec_ok]
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_⟩
      rw [hinv, hst]
      have : 256 ≤ x.val := by have : ¬ x.val < 256 := hn; omega
      constructor
      · intro hall n hn'
        by_cases hne : n = it.start.val
        · subst hne; omega
        · exact hall n (by omega)
      · intro hall n hn'
        exact hall n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = filled.length := by omega
    rw [this] at hinv
    exact hinv

/-! ## SHAKE128's output, block by block -/

theorem shake_take (M : List Byte) (m n : ℕ) (h : m ≤ n) :
    (rind.spec.shake128 M n).take m = rind.spec.shake128 M m := by
  unfold rind.spec.shake128 sponge
  exact squeeze_take _ _ _ _ h

theorem length_shake (M : List Byte) (n : ℕ) : (rind.spec.shake128 M n).length = n :=
  length_sponge _ _ _ _

/-- Further output's candidates follow the first `a` bytes'. -/
theorem accB_extend (M : List Byte) (a b : ℕ) (ha : a % 3 = 0) (hab : a ≤ b) :
    accB (rind.spec.shake128 M a) ++ accB ((rind.spec.shake128 M b).drop a) = accB (rind.spec.shake128 M b) := by
  conv_rhs => rw [← List.take_append_drop a (rind.spec.shake128 M b)]
  rw [shake_take M a b hab]
  simp only [accB]
  rw [accepted_append _ _ (by rw [length_shake]; exact ha), List.map_append]

/-- A lane's polynomial and count, after `c` bytes of SHAKE128's output on `M`. -/
def Lane (M : List Byte) (c : ℕ) (p : Coeffs) (f : Usize) : Prop :=
  Filled (accB (rind.spec.shake128 M c)) p f.val

/-! ## A further block per lane -/

/-- The block loop reads each lane's next 168 bytes into its polynomial. -/
theorem block_loop_spec (M : ℕ → List Byte) (done1 count : Usize) (c : ℕ) (hc3 : c % 3 = 0)
    (hcount : count.val ≤ 8) (block : Std.Array (Std.Array U8 168#usize) 8#usize)
    (hblock : ∀ n < count.val, bv (block.val[n]!).val = (rind.spec.shake128 (M n) (c + 168)).drop c)
    (a : Slice Coeffs) (ha : done1.val + count.val ≤ a.length) (filled : Std.Array Usize 8#usize)
    (hl : ∀ n < count.val, Lane (M n) c (a.val[done1.val + n]!) (filled.val[n]!)) :
    mid.mldsa.expand_a_loop0_loop2_loop0 { start := 0#usize, «end» := count } a done1 filled block ⦃ r =>
      r.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, Lane (M n) (c + 168) (r.1.val[done1.val + n]!) (r.2.val[n]!) ⦄ := by
  unfold mid.mldsa.expand_a_loop0_loop2_loop0
  have hal : a.val.length = a.length := rfl
  apply range_loop' (σ := Slice Coeffs × Std.Array Usize 8#usize) count.val
    (fun t (g : Slice Coeffs × Std.Array Usize 8#usize) => g.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → g.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, Lane (M n) (if n < t then c + 168 else c) (g.1.val[done1.val + n]!) (g.2.val[n]!))
    _ _ _ { start := 0#usize, «end» := count } (a, filled) rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simpa using hl n hn⟩
  rintro it ⟨g, f⟩ he' hs' ⟨hgl, hun, hinv⟩
  unfold mid.mldsa.expand_a_loop0_loop2_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = a.length := hgl
    have hfl : f.val.length = 8 := f.property
    step as ⟨i, hi⟩
    step as ⟨mp, back, hmp, hback⟩
    step as ⟨i1, hi1⟩
    step as ⟨a1, ha1⟩
    simp only [lift, bind_ok]
    have hmp' : mp = g.val[done1.val + it.start.val]! := by
      rw [hmp, ← getElem!_pos g.val i.val (by omega), hi]
    have hi1' : i1 = f.val[it.start.val]! := by
      rw [hi1, getElem!_pos f.val _ (by omega)]
    have ha1' : a1 = block.val[it.start.val]! := by
      rw [ha1, getElem!_pos block.val _ (by simp; omega)]
    have hlane := hinv it.start.val (by omega)
    rw [ite_eq_right (by omega)] at hlane
    have hsl : a1.to_slice.length = 168 := by
      show a1.to_slice.val.length = 168
      rw [Std.Array.val_to_slice]; exact a1.property
    step with rej_uniform_spec (accB (rind.spec.shake128 (M it.start.val) c)) mp i1 a1.to_slice
      (by rw [hsl]) (by rw [hsl]; omega) (by rw [hmp', hi1']; exact hlane) as ⟨i2, a2, hf2⟩
    step as ⟨a3, ha3⟩
    have hacc : acc a1.to_slice.val = accB ((rind.spec.shake128 (M it.start.val) (c + 168)).drop c) := by
      rw [Std.Array.val_to_slice, ha1', acc, hblock it.start.val (by omega)]
    rw [hacc, accB_extend _ _ _ hc3 (by omega)] at hf2
    refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_, ?_⟩
    · rw [hback]
      simp [Slice.length, hgl']
    · intro idx hidx
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hun idx hidx
    · intro n hn
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ha3, Std.Array.set_val_eq,
        list_set_getElem! _ _ _ (by omega)]
      have hinvn := hinv n hn
      by_cases hnt : it.start.val = n
      · subst hnt
        have c1 : it.start.val < it1.start.val := by omega
        have c2 : i.val = done1.val + it.start.val := hi
        rw [ite_eq_left c1, ite_eq_left c2, ite_eq_left rfl]
        exact hf2
      · have c2 : i.val ≠ done1.val + n := by omega
        rw [ite_eq_right c2, ite_eq_right hnt]
        by_cases hlt' : n < it.start.val
        · rw [ite_eq_left hlt'] at hinvn
          rwa [ite_eq_left (show n < it1.start.val by omega)]
        · rw [ite_eq_right hlt'] at hinvn
          rwa [ite_eq_right (show ¬ n < it1.start.val by omega)]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have hend : it.start.val = count.val := by omega
    refine ⟨hgl, hun, fun n hn => ?_⟩
    have := hinv n hn
    rwa [hend, ite_eq_left hn] at this

/-! ## Squeezing until every lane is full -/

/-- A lane holding 256 candidates holds `RejNTTPoly`'s coefficients. -/
theorem lane_full (M : List Byte) (bound L : ℕ) (P : List Zq)
    (hP : rejNTTLoop [] (rind.spec.shake128 M bound) = some P) (p : Coeffs) (f : Usize)
    (hl : Lane M L p f) (hf : 256 ≤ f.val) :
    ∀ k < 256, (p.val[k]!).val = ((P[k]!).val : ℤ) := by
  obtain ⟨h1, h2⟩ := hl
  have hS : ∀ c ≤ bound + L, (rind.spec.shake128 M (bound + L)).take c = rind.spec.shake128 M c :=
    fun c hc => shake_take M c _ hc
  rw [← hS bound (by omega)] at hP
  have hlen : 256 ≤ (accepted ((rind.spec.shake128 M (bound + L)).take L)).length := by
    rw [hS L (by omega)]
    simp only [accB, List.length_map] at h1
    omega
  have hPe := rejNTTLoop_any _ bound L P hP hlen
  rw [hS L (by omega)] at hPe hlen
  intro k hk
  rw [h2 k (by omega), hPe, getElem!_pos _ k (by simp only [accB, List.length_map]; omega),
    getElem!_pos _ k (by simp; omega)]
  simp

/-- A lane short of 256 candidates has not reached the bound. -/
theorem lane_short (M : List Byte) (bound L : ℕ) (P : List Zq)
    (hP : rejNTTLoop [] (rind.spec.shake128 M bound) = some P) (p : Coeffs) (f : Usize)
    (hl : Lane M L p f) (hf : f.val < 256) : L < bound := by
  by_contra hb
  have hS : ∀ c ≤ L, (rind.spec.shake128 M L).take c = rind.spec.shake128 M c :=
    fun c hc => shake_take M c _ hc
  rw [← hS bound (by omega)] at hP
  have := (rejNTTLoop_take _ bound L (by omega) P hP).1
  rw [hS L le_rfl] at this
  have h1 := hl.1
  simp only [accB, List.length_map] at h1
  omega

/-- Squeezing a block per lane until every lane holds 256 candidates leaves
each with `RejNTTPoly`'s coefficients, when each finishes within `bound`
bytes. -/
theorem fill_loop_spec (h : RunsSha3) (M : ℕ → List Byte) (bound : ℕ) (P : ℕ → List Zq)
    (done1 count : Usize) (hcount : 1 ≤ count.val ∧ count.val ≤ 8)
    (hP : ∀ n < count.val, rejNTTLoop [] (rind.spec.shake128 (M n) bound) = some (P n))
    (a0 : Slice Coeffs) (ha0 : done1.val + count.val ≤ a0.length) :
    ∀ (m : ℕ) (a : Slice Coeffs) (xof : mid.sha3.Shake8x 168#usize) (filled : Std.Array Usize 8#usize),
      a.length = a0.length →
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → a.val[idx]! = a0.val[idx]!) →
      xof.lanes.val = count.val → Squeezing8 xof M (5 + m) →
      (∀ n < count.val, Lane (M n) (840 + 168 * m) (a.val[done1.val + n]!) (filled.val[n]!)) →
      mid.mldsa.expand_a_loop0_loop2 a done1 count xof filled ⦃ r =>
        r.length = a0.length ∧
        (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.val[idx]! = a0.val[idx]!) ∧
        ∀ n < count.val, ∀ k < 256, ((r.val[done1.val + n]!).val[k]!).val = (((P n)[k]!).val : ℤ) ⦄ := by
  intro m a xof filled hal hun hxl hx hl
  unfold mid.mldsa.expand_a_loop0_loop2
  refine loop_ghost (fun m (x : Slice Coeffs × mid.sha3.Shake8x 168#usize × Std.Array Usize 8#usize) =>
      x.1.length = a0.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → x.1.val[idx]! = a0.val[idx]!) ∧
      x.2.1.lanes.val = count.val ∧ Squeezing8 x.2.1 M (5 + m) ∧
      ∀ n < count.val, Lane (M n) (840 + 168 * m) (x.1.val[done1.val + n]!) (x.2.2.val[n]!)) _ _ bound ?_ m
    (a, xof, filled) ⟨hal, hun, hxl, hx, hl⟩
  rintro m ⟨a, xof, filled⟩ ⟨hal, hun, hxl, hx, hl⟩
  simp only at hal hun hxl hx hl ⊢
  unfold mid.mldsa.expand_a_loop0_loop2.body
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } filled.to_slice
    (by show count.val ≤ filled.to_slice.val.length; rw [Std.Array.val_to_slice, filled.property]; scalar_tac)
    as ⟨s, hs, hsl⟩
  have hfl : filled.val.length = 8 := filled.property
  have hsv : ∀ n < count.val, s.val[n]! = filled.val[n]! := by
    intro n hn
    rw [hs, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, Nat.zero_add]
  step with all_filled_spec s as ⟨b, hb⟩
  split_ifs with hbt
  · simp only [WP.spec_ok]
    have hall := hb.1 hbt
    refine ⟨hal, hun, fun n hn k hk => ?_⟩
    have hf : 256 ≤ (filled.val[n]!).val := by
      rw [← hsv n hn]
      exact hall n (by rw [hsl]; exact hn)
    exact lane_full (M n) bound _ (P n) (hP n hn) _ _ (hl n hn) hf k hk
  · have hsome : ∃ n < count.val, (filled.val[n]!).val < 256 := by
      by_contra hne
      simp only [not_exists, not_and, not_lt] at hne
      exact hbt (hb.2 fun n hn => by rw [hsv n (by rw [hsl] at hn; exact hn)]; exact hne n (by rw [hsl] at hn; exact hn))
    obtain ⟨n0, hn0, hf0⟩ := hsome
    have hmb := lane_short (M n0) bound _ (P n0) (hP n0 hn0) _ _ (hl n0 hn0) hf0
    step with shake8x_squeeze_spec h (N := 168#usize) (by decide) (by decide) xof M (5 + m) hx _ as ⟨xof1, block1, hx1l, hx1, hblk⟩
    step with block_loop_spec M done1 count (840 + 168 * m) (by omega) hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        show _ = (sponge 168 shakePad (M n) _).drop _
        congr 2 <;> ring)
      a (by omega) filled hl as ⟨a2, filled1, ha2l, ha2u, ha2⟩
    refine ⟨m + 1, by rw [ha2l, hal], fun idx hidx => by rw [ha2u idx hidx, hun idx hidx],
      by rw [hx1l, hxl], by rw [show 5 + (m + 1) = 5 + m + 168 / 168 by omega]; exact hx1,
      fun n hn => by rw [show 840 + 168 * (m + 1) = 840 + 168 * m + 168 by ring]; exact ha2 n hn, by omega⟩

end MlDsaExpand

end rind.aarch64
