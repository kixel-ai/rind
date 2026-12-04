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

/-- The coefficients `CoeffFromThreeBytes` accepts from `l`'s whole 3-byte
groups, as numbers. -/
abbrev acc (l : List U8) : List ℕ := (accepted (bv l)).map Fin.val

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
  simp only [acc, bv, List.map_append]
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
    simpa [acc, accepted, bv] using hf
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

end MlDsaExpand

end rind.aarch64
