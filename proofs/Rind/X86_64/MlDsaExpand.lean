module
public import Rind.X86_64.MlDsaBall
public import Rind.MlDsaSample
@[expose] public section

/-!
# ML-DSA's `ExpandA` on x86_64

`expand_a` computes FIPS 204's `ExpandA` (Algorithm 32) whenever each
`RejNTTPoly` finishes within the bytes of SHAKE128 output a bound allows. rind
squeezes 840 bytes per lane, then 168-byte blocks until
every lane has 256 coefficients; each keeps `accepted`'s first 256
(`rind.spec.mldsa.rejNTTLoop_take`).
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa rind.spec.s2n

namespace rind.x86_64

open rind.x86_64.mldsa

/-- What meets a postcondition returns a value that does. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | _ => simp at h

/-- A step that returns `v` leaves what follows it, at `v`. -/
theorem bind_of_ok {α β : Type} {m : Result α} {v : α} (h : m = ok v) (f : α → Result β) :
    (do let x ← m; f x) = f v := by
  rw [h, bind_ok]

namespace MlDsaExpand

open rind.Loop MlDsaRoutines MlDsaPack MlDsaBall

/-! ## Candidates -/

/-- The coefficients `CoeffFromThreeBytes` accepts from `S`'s whole 3-byte
groups, as numbers. -/
abbrev accB (S : List Byte) : List ℕ := (accepted S).map Fin.val

/-- `accB` of bytes. -/
abbrev acc (l : List U8) : List ℕ := accB (bv l)

-- COPY-BEGIN assembly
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
-- COPY-END assembly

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

-- COPY-BEGIN assembly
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
-- COPY-END assembly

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
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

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
      Filled (W ++ acc buf.val) res.1 res.2.val ⦄ := by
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
that `r` holds, stopping at 256 coefficients. -/
theorem rej_uniform_spec (hcpu : MlDsaRoutines.Simd) (W : List ℕ) (r : Coeffs) (offset : Usize) (buf : Slice U8)
    (hb : buf.length % 3 = 0) (hbm : buf.length ≤ 840) (hf : Filled W r offset.val) :
    low.x86_64.mldsa.mldsa_rej_uniform_vartime r offset buf ⦃ res =>
      Filled (W ++ acc buf.val) res.2 res.1.val ⦄ := by
  have generic : low.generic.mldsa_poly.mldsa_rej_uniform_vartime r offset buf ⦃ res =>
      Filled (W ++ acc buf.val) res.2 res.1.val ⦄ := by
    unfold low.generic.mldsa_poly.mldsa_rej_uniform_vartime
    apply WP.spec_bind (rej_loop_spec W buf hb hbm r offset 0#usize (by simp) (by simp)
      (by simpa [acc, accB, accepted, bv] using hf))
    rintro ⟨a, ctr⟩ h
    exact (WP.spec_ok (ctr, a)).mpr h
-- COPY-BEGIN assembly
  refine rej_uniform_dispatch hcpu r offset buf _ (fun h0 h24 c r1 hc hr1 => ?_) generic
  have hW : W = [] := List.length_eq_zero_iff.mp (by have := hf.1; omega)
  subst hW
  rw [rejOut_eq _ (by omega)] at hc hr1
  refine ⟨by rw [hc]; simp, fun k hk => ?_⟩
  rw [hc] at hk
  have hk' : k < (acc buf.val).length := by simp only [List.length_take] at hk; omega
  rw [hr1 k hk, List.nil_append, getElem!_pos _ k hk, getElem!_pos _ k hk', List.getElem_take]
-- COPY-END assembly
  -- generic: exact generic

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
    mid.mldsa.squeeze_batch_loop iter rho done1 l total seeds ⦃ r =>
      ∀ n < 8, done1.val + n < total.val → bv (r.val[n]!).val = seed (bv rho.val) l.val (done1.val + n) ⦄ := by
  unfold mid.mldsa.squeeze_batch_loop
  apply range_loop' (σ := Std.Array (Std.Array U8 34#usize) 8#usize) 8
    (fun t (g : Std.Array (Std.Array U8 34#usize) 8#usize) =>
      ∀ n < t, done1.val + n < total.val → bv (g.val[n]!).val = seed (bv rho.val) l.val (done1.val + n)) _ _ _
    iter seeds he (by omega) (by rw [hs]; intro n hn; omega)
  rintro it g he' hs' hinv
  unfold mid.mldsa.squeeze_batch_loop.body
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
theorem block_loop_spec (hcpu : MlDsaRoutines.Simd) (M : ℕ → List Byte) (done1 count : Usize) (c : ℕ) (hc3 : c % 3 = 0)
    (hcount : count.val ≤ 8) (block : Std.Array (Std.Array U8 168#usize) 8#usize)
    (hblock : ∀ n < count.val, bv (block.val[n]!).val = (rind.spec.shake128 (M n) (c + 168)).drop c)
    (a : Slice Coeffs) (ha : done1.val + count.val ≤ a.length) (filled : Std.Array Usize 8#usize)
    (hl : ∀ n < count.val, Lane (M n) c (a.val[done1.val + n]!) (filled.val[n]!)) :
    mid.mldsa.expand_batch_loop1_loop0 { start := 0#usize, «end» := count } a done1 filled block ⦃ r =>
      r.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, Lane (M n) (c + 168) (r.1.val[done1.val + n]!) (r.2.val[n]!) ⦄ := by
  unfold mid.mldsa.expand_batch_loop1_loop0
  have hal : a.val.length = a.length := rfl
  apply range_loop' (σ := Slice Coeffs × Std.Array Usize 8#usize) count.val
    (fun t (g : Slice Coeffs × Std.Array Usize 8#usize) => g.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → g.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, Lane (M n) (if n < t then c + 168 else c) (g.1.val[done1.val + n]!) (g.2.val[n]!))
    _ _ _ { start := 0#usize, «end» := count } (a, filled) rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simpa using hl n hn⟩
  rintro it ⟨g, f⟩ he' hs' ⟨hgl, hun, hinv⟩
  unfold mid.mldsa.expand_batch_loop1_loop0.body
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
    step with rej_uniform_spec hcpu (accB (rind.spec.shake128 (M it.start.val) c)) mp i1 a1.to_slice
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

/-! ## The first 840 bytes per lane -/

/-- The first loop reads each lane's first 840 bytes into its polynomial. -/
theorem first_loop_spec (hcpu : MlDsaRoutines.Simd) (M : ℕ → List Byte) (done1 count : Usize) (hcount : count.val ≤ 8)
    (buf : Std.Array (Std.Array U8 840#usize) 8#usize)
    (hbuf : ∀ n < count.val, bv (buf.val[n]!).val = rind.spec.shake128 (M n) 840)
    (a : Slice Coeffs) (ha : done1.val + count.val ≤ a.length) (filled : Std.Array Usize 8#usize) :
    mid.mldsa.expand_batch_loop0 { start := 0#usize, «end» := count } a done1 buf filled ⦃ r =>
      r.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, Lane (M n) 840 (r.1.val[done1.val + n]!) (r.2.val[n]!) ⦄ := by
  unfold mid.mldsa.expand_batch_loop0
  have hal : a.val.length = a.length := rfl
  apply range_loop' (σ := Slice Coeffs × Std.Array Usize 8#usize) count.val
    (fun t (g : Slice Coeffs × Std.Array Usize 8#usize) => g.1.length = a.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → g.1.val[idx]! = a.val[idx]!) ∧
      ∀ n < t, Lane (M n) 840 (g.1.val[done1.val + n]!) (g.2.val[n]!))
    _ _ _ { start := 0#usize, «end» := count } (a, filled) rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simp at hn⟩
  rintro it ⟨g, f⟩ he' hs' ⟨hgl, hun, hinv⟩
  unfold mid.mldsa.expand_batch_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = a.length := hgl
    have hfl : f.val.length = 8 := f.property
    step as ⟨i, hi⟩
    step as ⟨mp, back, hmp, hback⟩
    step as ⟨a1, ha1⟩
    simp only [lift, bind_ok]
    have ha1' : a1 = buf.val[it.start.val]! := by
      rw [ha1, getElem!_pos buf.val _ (by simp; omega)]
    have hsl : a1.to_slice.length = 840 := by
      show a1.to_slice.val.length = 840
      rw [Std.Array.val_to_slice]; exact a1.property
    step with rej_uniform_spec hcpu [] mp 0#usize a1.to_slice (by rw [hsl]) (by rw [hsl])
      ⟨by simp, fun k hk => by simp at hk⟩ as ⟨i2, a2, hf2⟩
    step as ⟨a3, ha3⟩
    have hacc : acc a1.to_slice.val = accB (rind.spec.shake128 (M it.start.val) 840) := by
      rw [Std.Array.val_to_slice, ha1', acc, hbuf it.start.val (by omega)]
    rw [List.nil_append, hacc] at hf2
    refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_, ?_⟩
    · rw [hback]
      simp [Slice.length, hgl']
    · intro idx hidx
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hun idx hidx
    · intro n hn
      rw [hback, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ha3, Std.Array.set_val_eq,
        list_set_getElem! _ _ _ (by omega)]
      by_cases hnt : it.start.val = n
      · subst hnt
        have c2 : i.val = done1.val + it.start.val := hi
        rw [ite_eq_left c2, ite_eq_left rfl]
        exact hf2
      · have c2 : i.val ≠ done1.val + n := by omega
        rw [ite_eq_right c2, ite_eq_right hnt]
        exact hinv n (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have hend : it.start.val = count.val := by omega
    rw [hend] at hinv
    exact ⟨hgl, hun, hinv⟩

/-! ## `nttunpack` into the NTT's order -/

/-- The unpacking loop puts entries `done1` to `done1 + count - 1` in the
NTT's order and leaves the rest. -/
theorem unpack_loop_spec (hcpu : MlDsaRoutines.Simd) (a : Slice Coeffs) (done1 count : Usize) (ha : done1.val + count.val ≤ a.length) :
    mid.mldsa.expand_batch_loop2 { start := 0#usize, «end» := count } a done1 ⦃ r =>
      r.length = a.length ∧
      (∀ idx, idx < done1.val ∨ done1.val + count.val ≤ idx → r.val[idx]! = a.val[idx]!) ∧
      ∀ n < count.val, ∀ k < 256, (r.val[done1.val + n]!).val[layout k]! = (a.val[done1.val + n]!).val[k]! ⦄ := by
  unfold mid.mldsa.expand_batch_loop2
  have hal : a.val.length = a.length := rfl
  apply range_loop (σ := Slice Coeffs) count.val (fun t (g : Slice Coeffs) =>
      g.length = a.length ∧ (∀ idx, idx < done1.val ∨ done1.val + t ≤ idx → g.val[idx]! = a.val[idx]!) ∧
      ∀ n < t, ∀ k < 256, (g.val[done1.val + n]!).val[layout k]! = (a.val[done1.val + n]!).val[k]!)
    _ _ { start := 0#usize, «end» := count } a rfl (by simp)
    ⟨rfl, fun _ _ => rfl, fun n hn => by simp at hn⟩
  rintro it g he' hs' ⟨hgl, hrest, hdone⟩
  unfold mid.mldsa.expand_batch_loop2.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl' : g.val.length = a.length := hgl
    step as ⟨i, hi⟩
    step as ⟨mp, back, hmp, hback⟩
    step with mldsa_nttunpack_spec hcpu mp as ⟨mp1, hmp1⟩
    have hmpa : mp = a.val[done1.val + it.start.val]! := by
      rw [hmp, ← getElem!_pos g.val _ (by rw [hgl', hi]; omega), hi, hrest _ (Or.inr (by omega))]
    refine ⟨by rw [he1]; exact he', hst, by omega, ?_, fun idx hidx => ?_, fun n hn k hk => ?_⟩
    · rw [hback]; simp [Slice.length, hgl']
    · rw [hback, Slice.set_val_eq, hi, getElem!_set_ne _ _ _ _ (by omega)]
      exact hrest idx (by omega)
    · rw [hback, Slice.set_val_eq, hi]
      by_cases hne : n = it.start.val
      · subst hne
        rw [getElem!_set_self _ _ _ (by omega), hmp1 k hk, hmpa]
      · rw [getElem!_set_ne _ _ _ _ (by omega)]
        exact hdone n (by omega) k hk
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = count.val := by omega
    rw [this] at hrest hdone
    exact ⟨hgl, hrest, hdone⟩

/-! ## Squeezing until every lane is full -/

/-- SHAKE128's output on `M` has 256 candidates within some whole number of
3-byte groups, and `f` is the first 256, `RejNTTPoly`'s coefficients. -/
def Full (M : List Byte) (f : ℕ → ℤ) : Prop :=
  ∃ c, c % 3 = 0 ∧ 256 ≤ (accB (rind.spec.shake128 M c)).length ∧
    ∀ k < 256, f k = (((accB (rind.spec.shake128 M c))[k]! : ℕ) : ℤ)

theorem Full.bound {M : List Byte} {f : ℕ → ℤ} (h : Full M f) (k : ℕ) (hk : k < 256) :
    0 ≤ f k ∧ f k < 8380417 := by
  obtain ⟨c, -, hc, hf⟩ := h
  rw [hf k hk, getElem!_pos _ k (by omega)]
  simp only [accB, List.length_map] at hc
  simp only [accB, List.getElem_map]
  have : ((accepted (rind.spec.shake128 M c))[k]'(by omega)).val < 8380417 := Fin.isLt _
  omega

/-- They are `RejNTTPoly`'s for any bound it finishes within. -/
theorem Full.eq {M : List Byte} {f : ℕ → ℤ} (h : Full M f) (bound : ℕ) (P : List Zq)
    (hP : rejNTTLoop [] (rind.spec.shake128 M bound) = some P) :
    ∀ k < 256, f k = ((P[k]!).val : ℤ) := by
  obtain ⟨L, -, h1, h2⟩ := h
  have hS : ∀ c ≤ bound + L, (rind.spec.shake128 M (bound + L)).take c = rind.spec.shake128 M c :=
    fun c hc => shake_take M c _ hc
  rw [← hS bound (by omega)] at hP
  have hlen : 256 ≤ (accepted ((rind.spec.shake128 M (bound + L)).take L)).length := by
    rw [hS L (by omega)]
    simpa only [accB, List.length_map] using h1
  have hPe := rejNTTLoop_any _ bound L P hP hlen
  rw [hS L (by omega)] at hPe hlen
  intro k hk
  rw [h2 k hk, hPe, getElem!_pos _ k (by simp only [accB, List.length_map]; omega),
    getElem!_pos _ k (by simp; omega)]
  simp

/-- A lane holding 256 candidates holds `RejNTTPoly`'s coefficients. -/
theorem lane_full (M : List Byte) (c : ℕ) (hc : c % 3 = 0) (p : Coeffs) (f : Usize)
    (hl : Lane M c p f) (hf : 256 ≤ f.val) : Full M fun k => (p.val[k]!).val := by
  obtain ⟨h1, h2⟩ := hl
  exact ⟨c, hc, by omega, fun k hk => h2 k (by omega)⟩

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
      mid.mldsa.expand_batch_loop1 a done1 count xof filled ⦃ r =>
        r.length = a0.length ∧
        (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.val[idx]! = a0.val[idx]!) ∧
        ∀ n < count.val, Full (M n) fun k => ((r.val[done1.val + n]!).val[k]!).val ⦄ := by
  intro m a xof filled hal hun hxl hx hl
  unfold mid.mldsa.expand_batch_loop1
  refine loop_ghost (fun m (x : Slice Coeffs × mid.sha3.Shake8x 168#usize × Std.Array Usize 8#usize) =>
      x.1.length = a0.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → x.1.val[idx]! = a0.val[idx]!) ∧
      x.2.1.lanes.val = count.val ∧ Squeezing8 x.2.1 M (5 + m) ∧
      ∀ n < count.val, Lane (M n) (840 + 168 * m) (x.1.val[done1.val + n]!) (x.2.2.val[n]!)) _ _ bound ?_ m
    (a, xof, filled) ⟨hal, hun, hxl, hx, hl⟩
  rintro m ⟨a, xof, filled⟩ ⟨hal, hun, hxl, hx, hl⟩
  simp only at hal hun hxl hx hl ⊢
  unfold mid.mldsa.expand_batch_loop1.body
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
    refine ⟨hal, hun, fun n hn => ?_⟩
    have hf : 256 ≤ (filled.val[n]!).val := by
      rw [← hsv n hn]
      exact hall n (by rw [hsl]; exact hn)
    exact lane_full (M n) _ (by omega) _ _ (hl n hn) hf
  · have hsome : ∃ n < count.val, (filled.val[n]!).val < 256 := by
      by_contra hne
      simp only [not_exists, not_and, not_lt] at hne
      exact hbt (hb.2 fun n hn => by rw [hsv n (by rw [hsl] at hn; exact hn)]; exact hne n (by rw [hsl] at hn; exact hn))
    obtain ⟨n0, hn0, hf0⟩ := hsome
    have hmb := lane_short (M n0) bound _ (P n0) (hP n0 hn0) _ _ (hl n0 hn0) hf0
    step with shake8x_squeeze_spec h (N := 168#usize) (by decide) (by decide) xof M (5 + m) hx _ as ⟨xof1, block1, hx1l, hx1, hblk⟩
    step with block_loop_spec h.mldsa M done1 count (840 + 168 * m) (by omega) hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        show _ = (sponge 168 shakePad (M n) _).drop _
        congr 2 <;> ring)
      a (by omega) filled hl as ⟨a2, filled1, ha2l, ha2u, ha2⟩
    refine ⟨m + 1, by rw [ha2l, hal], fun idx hidx => by rw [ha2u idx hidx, hun idx hidx],
      by rw [hx1l, hxl], by rw [show 5 + (m + 1) = 5 + m + 168 / 168 by omega]; exact hx1,
      fun n hn => by rw [show 840 + 168 * (m + 1) = 840 + 168 * m + 168 by ring]; exact ha2 n hn, by omega⟩

/-- `fill_loop_spec` without a bound: whenever the loop returns. -/
theorem fill_loop_dspec (h : RunsSha3) (M : ℕ → List Byte)
    (done1 count : Usize) (hcount : 1 ≤ count.val ∧ count.val ≤ 8)
    (a0 : Slice Coeffs) (ha0 : done1.val + count.val ≤ a0.length) :
    ∀ (m : ℕ) (a : Slice Coeffs) (xof : mid.sha3.Shake8x 168#usize) (filled : Std.Array Usize 8#usize),
      a.length = a0.length →
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → a.val[idx]! = a0.val[idx]!) →
      xof.lanes.val = count.val → Squeezing8 xof M (5 + m) →
      (∀ n < count.val, Lane (M n) (840 + 168 * m) (a.val[done1.val + n]!) (filled.val[n]!)) →
      mid.mldsa.expand_batch_loop1 a done1 count xof filled ⦃ r =>
        r.length = a0.length ∧
        (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → r.val[idx]! = a0.val[idx]!) ∧
        ∀ n < count.val, Full (M n) fun k => ((r.val[done1.val + n]!).val[k]!).val ⦄div := by
  intro m a xof filled hal hun hxl hx hl
  unfold mid.mldsa.expand_batch_loop1
  refine loop_dspec (fun (x : Slice Coeffs × mid.sha3.Shake8x 168#usize × Std.Array Usize 8#usize) =>
      ∃ m, x.1.length = a0.length ∧
      (∀ idx, (idx < done1.val ∨ done1.val + count.val ≤ idx) → x.1.val[idx]! = a0.val[idx]!) ∧
      x.2.1.lanes.val = count.val ∧ Squeezing8 x.2.1 M (5 + m) ∧
      ∀ n < count.val, Lane (M n) (840 + 168 * m) (x.1.val[done1.val + n]!) (x.2.2.val[n]!)) _ _ ?_
    (a, xof, filled) ⟨m, hal, hun, hxl, hx, hl⟩
  rintro ⟨a, xof, filled⟩ ⟨m, hal, hun, hxl, hx, hl⟩
  simp only at hal hun hxl hx hl ⊢
  unfold mid.mldsa.expand_batch_loop1.body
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
  · simp only [WP.dspec_ok]
    have hall := hb.1 hbt
    refine ⟨hal, hun, fun n hn => ?_⟩
    have hf : 256 ≤ (filled.val[n]!).val := by
      rw [← hsv n hn]
      exact hall n (by rw [hsl]; exact hn)
    exact lane_full (M n) _ (by omega) _ _ (hl n hn) hf
  · step with shake8x_squeeze_spec h (N := 168#usize) (by decide) (by decide) xof M (5 + m) hx _ as ⟨xof1, block1, hx1l, hx1, hblk⟩
    step with block_loop_spec h.mldsa M done1 count (840 + 168 * m) (by omega) hcount.2 block1
      (fun n hn => by
        rw [hblk n (by omega)]
        show _ = (sponge 168 shakePad (M n) _).drop _
        congr 2 <;> ring)
      a (by omega) filled hl as ⟨a2, filled1, ha2l, ha2u, ha2⟩
    refine (WP.dspec_ok _).mpr ⟨m + 1, by rw [ha2l, hal], fun idx hidx => by rw [ha2u idx hidx, hun idx hidx],
      by rw [hx1l, hxl],
      by rw [show 5 + (m + 1) = 5 + m + 168 / 168 by omega]; exact hx1,
      fun n hn => by rw [show 840 + 168 * (m + 1) = 840 + 168 * m + 168 by ring]; exact ha2 n hn⟩

/-! ## Batches of up to eight entries -/

/-- `p` holds `ExpandA`'s entry `idx` for the seed `ρ`, in the NTT's order. -/
def Entry (rho : List Byte) (L idx : ℕ) (p : Coeffs) : Prop :=
  Full (seed rho L idx) fun k => (p.val[layout k]!).val

abbrev Batch := Std.Array (Std.Array U8 840#usize) 8#usize

/-- Every active lane has the first five SHAKE blocks for its matrix entry.
The returned state continues each of those same streams. -/
theorem squeeze_batch_spec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (done1 limit : Usize) (buf : Batch)
    (hlim : 1 ≤ limit.val ∧ limit.val ≤ 8) (hd : done1.val < K.val * L.val) :
    mid.mldsa.squeeze_batch P rho done1 limit buf ⦃ r =>
      r.1.1.val = min (K.val * L.val - done1.val) limit.val ∧ r.1.2.lanes.val = r.1.1.val ∧
      Squeezing8 r.1.2 (fun j => seed (bv rho.val) L.val (done1.val + j)) 5 ∧
      ∀ j < r.1.1.val, bv (r.2.val[j]!).val = rind.spec.shake128 (seed (bv rho.val) L.val (done1.val + j)) 840 ⦄ := by
  have htot' : K.val * L.val ≤ 64 := by
    have := Nat.mul_le_mul hKv hLv.2
    omega
  unfold mid.mldsa.squeeze_batch
  simp only [hK, hL, bind_ok]
  step as ⟨total, htotal⟩
  have htot : total.val ≤ 64 := by omega
  have hlt : done1.val < total.val := by omega
  step as ⟨i, hi⟩
  have hcnt : (if i < limit then ok i else ok limit) ⦃ x => x.val = min i.val limit.val ⦄ := by
    split_ifs with h8
    · simp only [WP.spec_ok]
      have : i.val < limit.val := h8
      omega
    · simp only [WP.spec_ok]
      have : ¬ i.val < limit.val := h8
      omega
  apply WP.spec_bind hcnt
  intro count hcount
  have hc1 : 1 ≤ count.val ∧ count.val ≤ 8 := by
    have : done1.val < total.val := hlt
    omega
  step with seeds_loop_spec rho L total done1 hLv.1 hlt htot { start := 0#usize, «end» := 8#usize } rfl rfl _
    as ⟨seeds1, hseeds⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } seeds1.to_slice
    (by show count.val ≤ seeds1.to_slice.val.length; rw [Std.Array.val_to_slice, seeds1.property]; scalar_tac)
    as ⟨s, hs, hsl⟩
  have hsv : ∀ j < count.val, s.val[j]! = seeds1.val[j]! := by
    intro j hj
    rw [hs, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by rw [seeds1.property]; scalar_tac, by omega⟩,
      Nat.zero_add]
  have hMs : ∀ j < count.val, bv (s.val[j]!).val = seed (bv rho.val) L.val (done1.val + j) := by
    intro j hj
    rw [hsv j hj, hseeds j (by omega) (by have : done1.val < total.val := hlt; omega)]
  step with shake8x_new_spec h 168#usize (by decide) (LEN := 34#usize) (by decide) s
    ⟨by rw [hsl]; exact hc1.1, by rw [hsl]; exact hc1.2⟩ as ⟨xof, hxl, hx⟩
  step with shake8x_squeeze_spec h (N := 840#usize) (by decide) (by decide) xof _ 0 hx _
    as ⟨xof1, buf1, hx1l, hx1, hbuf⟩
  have lanes : xof1.lanes.val = count.val := by rw [hx1l, hxl, hsl]
  refine ⟨by omega, lanes, ⟨hx1.1, hx1.2.1, fun j hj => ?_⟩, fun j hj => ?_⟩
  · dsimp only
    rw [← hMs j (by omega)]
    exact hx1.2.2 j hj
  · rw [← hMs j hj, hbuf j (by rw [hxl, hsl]; exact hj)]
    rfl

/-- `expand_batch` writes the next entries from `done1` on, up to `limit`, to
`a` from `at1` on, when each finishes within `bound` bytes. -/
theorem expand_batch_spec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (done1 : Usize) (a : Slice Coeffs) (at1 limit : Usize)
    (hlim : 1 ≤ limit.val ∧ limit.val ≤ 8) (hd : done1.val < K.val * L.val)
    (hat : at1.val + min (K.val * L.val - done1.val) limit.val ≤ a.length)
    (bound : ℕ) (Pf : ℕ → List Zq) (hP : ∀ idx < K.val * L.val,
      rejNTTLoop [] (rind.spec.shake128 (seed (bv rho.val) L.val idx) bound) = some (Pf idx)) :
    mid.mldsa.expand_batch P rho done1 a at1 limit ⦃ r => r.1.val = min (K.val * L.val - done1.val) limit.val ∧
      r.2.length = a.length ∧ (∀ idx < at1.val, r.2.val[idx]! = a.val[idx]!) ∧
      ∀ n < r.1.val, Entry (bv rho.val) L.val (done1.val + n) (r.2.val[at1.val + n]!) ⦄ := by
  unfold mid.mldsa.expand_batch
  refine WP.spec_bind (squeeze_batch_spec h P K L hK hL hKv hLv rho done1 limit _ hlim hd) ?_
  rintro ⟨⟨count, xof1⟩, buf1⟩ ⟨hcount, lanes, hx1, hbuf⟩
  dsimp only at hcount lanes hx1 hbuf ⊢
  have hc1 : 1 ≤ count.val ∧ count.val ≤ 8 := by omega
  step with first_loop_spec h.mldsa _ at1 count hc1.2 buf1 hbuf a (by omega) _
    as ⟨a3, filled1, ha3l, ha3u, ha3⟩
  step with fill_loop_spec h (fun j => seed (bv rho.val) L.val (done1.val + j)) bound (fun n => Pf (done1.val + n)) at1 count hc1
    (fun n hn => hP _ (by omega))
    a3 (by omega) 0 a3 xof1 filled1 rfl (fun _ _ => rfl) lanes
    hx1 (fun n hn => by simpa using ha3 n hn)
    as ⟨a4, ha4l, ha4u, ha4⟩
  step with unpack_loop_spec h.mldsa a4 at1 count (by omega) as ⟨a5, ha5l, ha5u, ha5⟩
  refine ⟨by omega, by omega, fun idx hidx => ?_, fun n hn => ?_⟩
  · rw [ha5u idx (Or.inl hidx), ha4u idx (Or.inl hidx), ha3u idx (Or.inl hidx)]
  · obtain ⟨c, hc3, hc, hv⟩ := ha4 n hn
    exact ⟨c, hc3, hc, fun k hk => by dsimp only; rw [ha5 n hn k hk]; exact hv k hk⟩

/-- `expand_batch_spec` without a bound: whenever it returns. -/
theorem expand_batch_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (done1 : Usize) (a : Slice Coeffs) (at1 limit : Usize)
    (hlim : 1 ≤ limit.val ∧ limit.val ≤ 8) (hd : done1.val < K.val * L.val)
    (hat : at1.val + min (K.val * L.val - done1.val) limit.val ≤ a.length) :
    mid.mldsa.expand_batch P rho done1 a at1 limit ⦃ r => r.1.val = min (K.val * L.val - done1.val) limit.val ∧
      r.2.length = a.length ∧ (∀ idx < at1.val, r.2.val[idx]! = a.val[idx]!) ∧
      ∀ n < r.1.val, Entry (bv rho.val) L.val (done1.val + n) (r.2.val[at1.val + n]!) ⦄div := by
  unfold mid.mldsa.expand_batch
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (squeeze_batch_spec h P K L hK hL hKv hLv rho done1 limit _ hlim hd)) ?_
  rintro ⟨⟨count, xof1⟩, buf1⟩ ⟨hcount, lanes, hx1, hbuf⟩
  dsimp only at hcount lanes hx1 hbuf ⊢
  have hc1 : 1 ≤ count.val ∧ count.val ≤ 8 := by omega
  step with first_loop_spec h.mldsa _ at1 count hc1.2 buf1 hbuf a (by omega) _
    as ⟨a3, filled1, ha3l, ha3u, ha3⟩
  step with fill_loop_dspec h (fun j => seed (bv rho.val) L.val (done1.val + j)) at1 count hc1
    a3 (by omega) 0 a3 xof1 filled1 rfl (fun _ _ => rfl) lanes
    hx1 (fun n hn => by simpa using ha3 n hn)
    as ⟨a4, ha4l, ha4u, ha4⟩
  step with unpack_loop_spec h.mldsa a4 at1 count (by omega) as ⟨a5, ha5l, ha5u, ha5⟩
  apply (WP.dspec_ok _).mpr
  dsimp only
  refine ⟨by omega, by omega, fun idx hidx => ?_, fun n hn => ?_⟩
  · rw [ha5u idx (Or.inl hidx), ha4u idx (Or.inl hidx), ha3u idx (Or.inl hidx)]
  · obtain ⟨c, hc3, hc, hv⟩ := ha4 n hn
    exact ⟨c, hc3, hc, fun k hk => by dsimp only; rw [ha5 n hn k hk]; exact hv k hk⟩

/-! ## One entry, from its own SHAKE128 stream -/

/-- `expand_one`'s loop after `m` buffers of 840 bytes of SHAKE128 on `M`:
`a` differs from `a0` at most at `at1`, whose lane holds what they gave. -/
def OneInv (M : List Byte) (at1 : Usize) (a0 : Slice Coeffs) (m : ℕ)
    (x : Slice Coeffs × mid.sha3.SqueezingSponge 168#usize × Std.Array U8 840#usize × Usize) : Prop :=
  x.1.length = a0.length ∧ (∀ idx, idx ≠ at1.val → x.1.val[idx]! = a0.val[idx]!) ∧
    Squeezing x.2.1 shakePad M (5 * m) ∧ Lane M (840 * m) (x.1.val[at1.val]!) x.2.2.2

/-- Reading 840 bytes more and sampling from them, whatever follows, takes
`OneInv` a buffer on. -/
theorem one_block (h : RunsSha3) (M : List Byte) (at1 : Usize) (a0 : Slice Coeffs)
    (hat : at1.val < a0.length) (m : ℕ) (a : Slice Coeffs) (xof : mid.sha3.SqueezingSponge 168#usize)
    (buf : Std.Array U8 840#usize) (filled : Usize) (hx : OneInv M at1 a0 m (a, xof, buf, filled)) :
    ∃ a' xof' buf' filled', OneInv M at1 a0 (m + 1) (a', xof', buf', filled') ∧ ∀ {β : Type}
    (f : Slice Coeffs → mid.sha3.SqueezingSponge 168#usize → Std.Array U8 840#usize → Usize → Result β), (do
      let (s, back) ← lift (Std.Array.to_slice_mut buf)
      let (xof1, s1) ← mid.sha3.SqueezingSponge.squeeze xof s
      let (mp, back1) ← Slice.index_mut_usize a at1
      let buf1 := back s1
      let s2 ← lift (Std.Array.to_slice buf1)
      let (filled1, mp1) ← low.x86_64.mldsa.mldsa_rej_uniform_vartime mp filled s2
      f (back1 mp1) xof1 buf1 filled1) = f a' xof' buf' filled' := by
  obtain ⟨hal, hun, hr, hl⟩ := hx
  simp only at hal hun hr hl
  have halv : a.val.length = a.length := rfl
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  have hbl : buf.to_slice.length = 840 := by
    show buf.to_slice.val.length = 840
    rw [Std.Array.val_to_slice]; exact buf.property
  obtain ⟨⟨xof1, s1⟩, e1, hs1l, hs1, hr1⟩ := eq_ok_of_spec (squeezing_squeeze_spec h (by decide) xof shakePad M _ hr
    buf.to_slice)
  rw [hbl] at hs1 hr1 hs1l
  rw [show (168#usize : Usize).val * (5 * m) = 840 * m by simp; ring] at hs1
  obtain ⟨⟨mp, back⟩, e2, hmp, hback⟩ := eq_ok_of_spec (Slice.index_mut_usize_spec a at1 (by omega))
  have hmp' : mp = a.val[at1.val]! := by rw [hmp, ← getElem!_pos a.val _ (by omega)]
  have hv : (buf.from_slice s1).val = s1.val := Std.Array.from_slice_val _ _ hs1l
  have hsl : (buf.from_slice s1).to_slice.length = 840 := by
    show (buf.from_slice s1).to_slice.val.length = 840
    rw [Std.Array.val_to_slice]; exact (buf.from_slice s1).property
  obtain ⟨⟨filled1, mp1⟩, e3, hf1⟩ := eq_ok_of_spec (rej_uniform_spec h.mldsa
    (accB (rind.spec.shake128 M (840 * m))) mp filled (buf.from_slice s1).to_slice (by rw [hsl]) (by rw [hsl])
    (by rw [hmp']; exact hl))
  have hacc : acc (buf.from_slice s1).to_slice.val =
      accB ((rind.spec.shake128 M (840 * m + 840)).drop (840 * m)) := by
    rw [Std.Array.val_to_slice, hv, acc, hs1]
    rfl
  rw [hacc, accB_extend _ _ _ (by omega) (by omega)] at hf1
  refine ⟨_, _, _, _, ⟨?_, fun idx hidx => ?_, by rw [Nat.mul_succ]; exact hr1, ?_⟩,
    fun f => (bind_of_ok e1 _).trans ((bind_of_ok e2 _).trans (bind_of_ok e3 _))⟩
  · dsimp only
    rw [hback]; simpa [Slice.length] using hal
  · dsimp only
    rw [hback, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hidx)]
    exact hun idx hidx
  · dsimp only
    rw [hback, Slice.set_val_eq, getElem!_set_self _ _ _ (by omega), Nat.mul_succ]
    exact hf1

/-- What `expand_one`'s loop returns. -/
def OneFull (M : List Byte) (at1 : Usize) (a0 r : Slice Coeffs) : Prop :=
  r.length = a0.length ∧ (∀ idx, idx ≠ at1.val → r.val[idx]! = a0.val[idx]!) ∧
    Full M fun k => ((r.val[at1.val]!).val[k]!).val

theorem OneInv.full {M : List Byte} {at1 : Usize} {a0 : Slice Coeffs} {m : ℕ}
    {x : Slice Coeffs × mid.sha3.SqueezingSponge 168#usize × Std.Array U8 840#usize × Usize}
    (hx : OneInv M at1 a0 m x) (hf : 256 ≤ x.2.2.2.val) : OneFull M at1 a0 x.1 :=
  ⟨hx.1, hx.2.1, lane_full M _ (by omega) _ _ hx.2.2.2 hf⟩

theorem one_loop_spec (h : RunsSha3) (M : List Byte) (bound : ℕ) (P : List Zq)
    (hP : rejNTTLoop [] (rind.spec.shake128 M bound) = some P)
    (at1 : Usize) (a0 : Slice Coeffs) (hat : at1.val < a0.length) (m : ℕ) (a : Slice Coeffs)
    (xof : mid.sha3.SqueezingSponge 168#usize) (buf : Std.Array U8 840#usize) (filled : Usize)
    (hx : OneInv M at1 a0 m (a, xof, buf, filled)) :
    mid.mldsa.expand_one_loop a at1 xof buf filled ⦃ r => OneFull M at1 a0 r ⦄ := by
  unfold mid.mldsa.expand_one_loop
  refine loop_ghost (OneInv M at1 a0) _ _ bound ?_ m (a, xof, buf, filled) hx
  rintro m ⟨a, xof, buf, filled⟩ hx
  unfold mid.mldsa.expand_one_loop.body
  simp only [mid.mldsa.N]
  split_ifs with hlt
  · have hlt' : filled.val < 256 := hlt
    have hmb := lane_short M bound _ P hP _ _ hx.2.2.2 hlt'
    obtain ⟨a', xof', buf', filled', hx', e⟩ := one_block h M at1 a0 hat m a xof buf filled hx
    rw [e fun a' xof' buf' filled' => ok (ControlFlow.cont (β := Slice Coeffs) (a', xof', buf', filled'))]
    exact (WP.spec_ok _).mpr ⟨m + 1, hx', by omega⟩
  · exact (WP.spec_ok _).mpr (hx.full (Nat.not_lt.mp hlt))

theorem one_loop_dspec (h : RunsSha3) (M : List Byte)
    (at1 : Usize) (a0 : Slice Coeffs) (hat : at1.val < a0.length) (m : ℕ) (a : Slice Coeffs)
    (xof : mid.sha3.SqueezingSponge 168#usize) (buf : Std.Array U8 840#usize) (filled : Usize)
    (hx : OneInv M at1 a0 m (a, xof, buf, filled)) :
    mid.mldsa.expand_one_loop a at1 xof buf filled ⦃ r => OneFull M at1 a0 r ⦄div := by
  unfold mid.mldsa.expand_one_loop
  refine loop_dspec (fun x => ∃ m, OneInv M at1 a0 m x) _ _ ?_ (a, xof, buf, filled) ⟨m, hx⟩
  rintro ⟨a, xof, buf, filled⟩ ⟨m, hx⟩
  unfold mid.mldsa.expand_one_loop.body
  simp only [mid.mldsa.N]
  split_ifs with hlt
  · obtain ⟨a', xof', buf', filled', hx', e⟩ := one_block h M at1 a0 hat m a xof buf filled hx
    rw [e fun a' xof' buf' filled' => ok (ControlFlow.cont (β := Slice Coeffs) (a', xof', buf', filled'))]
    exact (WP.dspec_ok _).mpr ⟨m + 1, hx'⟩
  · exact (WP.dspec_ok _).mpr (hx.full (Nat.not_lt.mp hlt))

/-- `expand_one`'s loop starts after one buffer, and leaves the entry in the
order `unpack` takes. Each target's `mldsa_nttunpack` has its own name, so this
gives only its result. -/
theorem one_loop_start (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L) (hLv : 0 < L.val)
    (rho : Std.Array U8 32#usize) (done1 : Usize) (a : Slice Coeffs) (at1 : Usize) (hat : at1.val < a.length) :
    ∃ (unpack : Coeffs → Result Coeffs) (a' : _) (xof : _) (buf : _) (filled : _),
      (∀ mp, unpack mp ⦃ r => ∀ j < 256, r.val[layout j]! = mp.val[j]! ⦄) ∧
      OneInv (seed (bv rho.val) L.val done1.val) at1 a 1 (a', xof, buf, filled) ∧
      mid.mldsa.expand_one P rho done1 a at1 = (do
        let a1 ← mid.mldsa.expand_one_loop a' at1 xof buf filled
        let (mp, back) ← Slice.index_mut_usize a1 at1
        let mp1 ← unpack mp
        ok (back mp1)) := by
  have hseed : ∃ sd : Std.Array U8 34#usize, bv sd.val = seed (bv rho.val) L.val done1.val ∧
      ∀ f : Std.Array U8 34#usize → Result (Slice Coeffs), (do
        let (s, back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Std.Array.repeat 34#usize 0#u8) { «end» := 32#usize }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s rho.to_slice
        let i1 ← done1 % L
        let seed2 ← Std.Array.update (back s2) 32#usize (UScalar.cast .U8 i1)
        let i3 ← done1 / L
        let i4 ← 32#usize + 1#usize
        let seed3 ← Std.Array.update seed2 i4 (UScalar.cast .U8 i3)
        f seed3) = f sd := by
    obtain ⟨⟨s, back⟩, p1, hs, hback⟩ := eq_ok_of_spec (m := core.array.Array.index_mut
      (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      (Std.Array.repeat 34#usize 0#u8) { «end» := 32#usize })
      (p := fun r => r.1.length = 32 ∧ ∀ s', (r.2 s').val = (Std.Array.repeat 34#usize 0#u8).val.setSlice! 0 s'.val)
      (by step*)
    obtain ⟨s2, p2, rfl⟩ := eq_ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
      rho.to_slice (by simpa using hs))
    obtain ⟨i1, p3, hi1⟩ := eq_ok_of_spec (m := done1 % L) (p := fun r => r.val = done1.val % L.val) (by step*)
    obtain ⟨sd2, p4, hsd2⟩ := eq_ok_of_spec (m := Std.Array.update (back rho.to_slice) 32#usize (UScalar.cast .U8 i1))
      (p := fun r => r.val = (back rho.to_slice).val.set 32 (UScalar.cast .U8 i1)) (by step*)
    obtain ⟨i3, p5, hi3⟩ := eq_ok_of_spec (m := done1 / L) (p := fun r => r.val = done1.val / L.val) (by step*)
    obtain ⟨i4, p6, hi4⟩ := eq_ok_of_spec (m := 32#usize + 1#usize) (p := fun r => r.val = 33) (by step*)
    obtain ⟨sd, p7, hsd⟩ := eq_ok_of_spec (m := Std.Array.update sd2 i4 (UScalar.cast .U8 i3))
      (p := fun r => r.val = sd2.val.set 33 (UScalar.cast .U8 i3)) (by step*)
    refine ⟨sd, ?_, fun f => ?_⟩
    swap
    · exact (bind_of_ok p1 _).trans <| (bind_of_ok p2 _).trans <| (bind_of_ok p3 _).trans <|
        (bind_of_ok p4 _).trans <| (bind_of_ok p5 _).trans <| (bind_of_ok p6 _).trans <| bind_of_ok p7 _
    rw [hsd, hsd2, hback, Std.Array.val_to_slice, seed_bytes _ _ _ _ (Std.Array.repeat 34#usize 0#u8).property
      rho.property, cast_u8_bv', cast_u8_bv', hi1, hi3]
    rfl
  obtain ⟨sd, hsd, e0⟩ := hseed
  obtain ⟨sp, e1, hsp⟩ := eq_ok_of_spec (sponge_new_spec 168#usize (by decide) 31#u8)
  obtain ⟨sp1, e2, hsp1⟩ := eq_ok_of_spec (sponge_absorb_spec h (by decide) sp [] hsp sd.to_slice)
  obtain ⟨xof, e3, hxof⟩ := eq_ok_of_spec (sponge_finish_spec (by decide) sp1 _ hsp1)
  rw [List.nil_append, Std.Array.val_to_slice, hsd] at hxof
  have h0 : OneInv (seed (bv rho.val) L.val done1.val) at1 a 0
      (a, xof, Std.Array.repeat 840#usize 0#u8, 0#usize) :=
    ⟨rfl, fun _ _ => rfl, hxof, by
      have : rind.spec.shake128 (seed (bv rho.val) L.val done1.val) 0 = [] :=
        List.eq_nil_of_length_eq_zero (length_shake _ _)
      simp [Lane, Filled, this, accB, accepted]⟩
  obtain ⟨a', xof', buf', filled', hx, e⟩ := one_block h _ at1 a hat 0 a xof _ _ h0
  refine ⟨_, a', xof', buf', filled', fun mp => mldsa_nttunpack_spec h.mldsa mp, hx, ?_⟩
  refine Eq.trans ?_ (e fun a' xof' buf' filled' => (do
    let a1 ← mid.mldsa.expand_one_loop a' at1 xof' buf' filled'
    let (mp, back) ← Slice.index_mut_usize a1 at1
    let mp1 ← (_ : Coeffs → Result Coeffs) mp
    ok (back mp1)))
  unfold mid.mldsa.expand_one
  simp only [hL, bind_ok, mid.mldsa.SEED_LEN, lift]
  rw [e0]
  simp only [e1, e2, e3, bind_ok]

theorem one_unpack_spec (unpack : Coeffs → Result Coeffs)
    (hu : ∀ mp, unpack mp ⦃ r => ∀ j < 256, r.val[layout j]! = mp.val[j]! ⦄) (M : List Byte) (at1 : Usize) (a0 a : Slice Coeffs)
    (hat : at1.val < a0.length) (ha : OneFull M at1 a0 a) :
    (do
      let (mp, back) ← Slice.index_mut_usize a at1
      let mp1 ← unpack mp
      ok (back mp1)) ⦃ r => r.length = a0.length ∧ (∀ idx, idx ≠ at1.val → r.val[idx]! = a0.val[idx]!) ∧
        Full M fun k => ((r.val[at1.val]!).val[layout k]!).val ⦄ := by
  obtain ⟨hal, hun, c, hc3, hc, hv⟩ := ha
  have halv : a.val.length = a.length := rfl
  step as ⟨mp, back, hmp, hback⟩
  step with hu mp as ⟨mp1, hmp1⟩
  refine ⟨by rw [hback]; simpa [Slice.length] using hal, fun idx hidx => ?_, c, hc3, hc, fun k hk => ?_⟩
  · rw [hback, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hidx)]
    exact hun idx hidx
  · dsimp only
    rw [hback, Slice.set_val_eq, getElem!_set_self _ _ _ (by omega), hmp1 k hk, hmp,
      ← getElem!_pos a.val _ (by omega)]
    exact hv k hk

/-- `expand_one` writes entry `done1` to `a[at1]`, when it finishes within
`bound` bytes. -/
theorem expand_one_spec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L) (hLv : 0 < L.val)
    (rho : Std.Array U8 32#usize) (done1 : Usize) (a : Slice Coeffs) (at1 : Usize) (hat : at1.val < a.length)
    (bound : ℕ) (Pf : List Zq)
    (hP : rejNTTLoop [] (rind.spec.shake128 (seed (bv rho.val) L.val done1.val) bound) = some Pf) :
    mid.mldsa.expand_one P rho done1 a at1 ⦃ r =>
      r.length = a.length ∧ (∀ idx, idx ≠ at1.val → r.val[idx]! = a.val[idx]!) ∧
      Entry (bv rho.val) L.val done1.val (r.val[at1.val]!) ⦄ := by
  obtain ⟨unpack, a', xof, buf, filled, hu, hx, e⟩ := one_loop_start h P L hL hLv rho done1 a at1 hat
  rw [e]
  exact WP.spec_bind (one_loop_spec h _ bound Pf hP at1 a hat 1 a' xof buf filled hx)
    fun a1 ha1 => one_unpack_spec unpack hu _ at1 a a1 hat ha1

/-- `expand_one_spec` without a bound: whenever it returns. -/
theorem expand_one_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (L : Usize) (hL : P.L = ok L) (hLv : 0 < L.val)
    (rho : Std.Array U8 32#usize) (done1 : Usize) (a : Slice Coeffs) (at1 : Usize) (hat : at1.val < a.length) :
    mid.mldsa.expand_one P rho done1 a at1 ⦃ r =>
      r.length = a.length ∧ (∀ idx, idx ≠ at1.val → r.val[idx]! = a.val[idx]!) ∧
      Entry (bv rho.val) L.val done1.val (r.val[at1.val]!) ⦄div := by
  obtain ⟨unpack, a', xof, buf, filled, hu, hx, e⟩ := one_loop_start h P L hL hLv rho done1 a at1 hat
  rw [e]
  exact WP.dspec_bind (one_loop_dspec h _ at1 a hat 1 a' xof buf filled hx)
    fun a1 ha1 => WP.spec_dspec _ _ _ (one_unpack_spec unpack hu _ at1 a a1 hat ha1)

/-- The batch loop writes each entry from `done1` on, when each finishes
within `bound` bytes. -/
theorem batches_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (total : Usize) (htotal : total.val = K.val * L.val)
    (bound : ℕ) (Pf : ℕ → List Zq) (hP : ∀ idx < K.val * L.val,
      rejNTTLoop [] (rind.spec.shake128 (seed (bv rho.val) L.val idx) bound) = some (Pf idx)) :
    ∀ (a : Slice Coeffs) (done1 : Usize), a.length = total.val → done1.val ≤ total.val →
      (∀ idx < done1.val, Entry (bv rho.val) L.val idx (a.val[idx]!)) →
      mid.mldsa.expand_a_loop P rho a total done1 ⦃ r => r.length = total.val ∧
        ∀ idx < total.val, Entry (bv rho.val) L.val idx (r.val[idx]!) ⦄ := by
  intro a done1 hal hd hinv
  unfold mid.mldsa.expand_a_loop
  refine loop_ghost (fun n (x : Slice Coeffs × Usize) => n = x.2.val ∧ x.1.length = total.val ∧
      x.2.val ≤ total.val ∧ ∀ idx < x.2.val, Entry (bv rho.val) L.val idx (x.1.val[idx]!))
    _ _ total.val ?_ done1.val (a, done1) ⟨rfl, hal, hd, hinv⟩
  rintro n ⟨a, done1⟩ ⟨rfl, hal, hd, hinv⟩
  simp only at hal hd hinv ⊢
  unfold mid.mldsa.expand_a_loop.body
  split_ifs with hlt
  · have hlt' : done1.val < total.val := hlt
    step with expand_batch_spec h P K L hK hL hKv hLv rho done1 a done1 8#usize (by decide) (by omega) (by omega) bound Pf hP
      as ⟨count, a1, hcount, ha1l, ha1u, ha1⟩
    step as ⟨done2, hdone2⟩
    refine ⟨by omega, by omega, fun idx hidx => ?_, by omega⟩
    by_cases hlo : idx < done1.val
    · rw [ha1u idx hlo]
      exact hinv idx hlo
    · have := ha1 (idx - done1.val) (by omega)
      rwa [show done1.val + (idx - done1.val) = idx by omega] at this
  · simp only [WP.spec_ok]
    have hlt' : ¬ done1.val < total.val := hlt
    exact ⟨hal, fun idx hidx => hinv idx (by omega)⟩

/-! ## `ExpandA` -/

/-- An `Option` `mapM` that succeeds gives each element's result. -/
theorem mapM_some {α β : Type} [Inhabited β] (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r →
      r.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = some r[i]!
  | [], r, h => by
    simp at h
    subst h
    simp
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    cases hy : f x with
    | none => simp [hy] at h
    | some y =>
      cases hys : l.mapM f with
      | none => simp [hy, hys] at h
      | some ys =>
        simp [hy, hys] at h
        subst h
        obtain ⟨h1, h2⟩ := mapM_some f l ys hys
        refine ⟨by simp [h1], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hy
        | succ i => simpa using h2 i (by simpa using hi)

theorem mapM_range_some {β : Type} [Inhabited β] (f : ℕ → Option β) (n : ℕ) (r : List β)
    (h : (List.range n).mapM f = some r) : r.length = n ∧ ∀ i < n, f i = some r[i]! := by
  obtain ⟨h1, h2⟩ := mapM_some f _ r h
  refine ⟨by simpa using h1, fun i hi => ?_⟩
  have := h2 i (by simpa using hi)
  rwa [List.getElem_range] at this

/-- `RejNTTPoly`'s coefficients are its loop's. -/
theorem rejNTTPoly_some (bound : ℕ) (ρ : List Byte) (p : Poly) (h : rejNTTPoly bound ρ = some p) :
    ∃ A, rejNTTLoop [] (G ρ bound) = some A ∧ ∀ k < 256, p[k]! = A[k]! := by
  unfold rejNTTPoly at h
  cases hA : rejNTTLoop [] (G ρ bound) with
  | none => rw [hA] at h; cases h
  | some A =>
    rw [hA] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hlen : 256 ≤ A.length := by
      rw [rejNTTLoop_eq _ [] (by simp), List.nil_append] at hA
      by_cases h256 : 256 ≤ (accepted (G ρ bound)).length
      · simp only [h256, ite_true, Option.some.injEq] at hA
        subst hA
        simp; omega
      · simp only [h256, ite_false, reduceCtorEq] at hA
    refine ⟨A, rfl, fun k hk => ?_⟩
    rw [getElem!_pos _ k (by simpa [n] using hk), getElem!_pos A k (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < A.length by omega)]

/-- The seed of entry `idx` is `ExpandA`'s. -/
theorem seed_eq (rho : List Byte) (L idx : ℕ) :
    seed rho L idx = rho ++ integerToBytes (idx % L) 1 ++ integerToBytes (idx / L) 1 := by
  simp [seed, integerToBytes]

/-- `ExpandA`'s entries, each `RejNTTPoly`'s loop within its bound. -/
theorem expandA_entries (p : Params) (b : Bounds) (rho : List Byte) (K L : ℕ) (hpk : p.k = K) (hpl : p.ℓ = L)
    (hL : 0 < L) (Ahat : List (List Poly)) (hA : expandA p b rho = some Ahat) :
    ∃ Pf : ℕ → List Zq, ∀ idx < K * L,
      rejNTTLoop [] (rind.spec.shake128 (seed rho L idx) b.rejNTT) = some (Pf idx) ∧
      ∀ k < 256, ((Ahat[idx / L]!)[idx % L]!)[k]! = (Pf idx)[k]! := by
  unfold expandA at hA
  rw [hpk, hpl] at hA
  have hrow := mapM_range_some _ _ _ hA
  have hentry : ∀ i < K, ∀ j < L,
      rejNTTPoly b.rejNTT (rho ++ integerToBytes j 1 ++ integerToBytes i 1) = some ((Ahat[i]!)[j]!) :=
    fun i hi j hj => (mapM_range_some _ _ _ (hrow.2 i hi)).2 j hj
  refine ⟨fun idx => (rejNTTLoop [] (rind.spec.shake128 (seed rho L idx) b.rejNTT)).getD [], fun idx hidx => ?_⟩
  have hi : idx / L < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : idx % L < L := Nat.mod_lt _ hL
  obtain ⟨A, hA1, hA2⟩ := rejNTTPoly_some _ _ _ (hentry _ hi _ hj)
  rw [G, ← seed_eq] at hA1
  exact ⟨by simp only [hA1]; rfl, fun k hk => by rw [hA2 k hk]; simp only [hA1]; rfl⟩

/-- An `Entry` is `ExpandA`'s, whenever that finishes within its bounds. -/
theorem Entry.eq {p : Params} {b : Bounds} {rho : List Byte} {K L : ℕ} (hpk : p.k = K) (hpl : p.ℓ = L)
    {Ahat : List (List Poly)} (hA : expandA p b rho = some Ahat) {i m : ℕ} (hi : i < K) (hm : m < L)
    {a : Coeffs} (h : Entry rho L (i * L + m) a) :
    ∀ k < 256, (a.val[layout k]!).val = ((((Ahat[i]!)[m]!)[k]!).val : ℤ) := by
  obtain ⟨Pf, hPe⟩ := expandA_entries p b rho K L hpk hpl (by omega) Ahat hA
  have hidx : i * L + m < K * L := by
    have : (i + 1) * L ≤ K * L := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  intro k hk
  obtain ⟨h1, h2⟩ := hPe _ hidx
  have h2 := h2 k hk
  rw [Nat.add_comm (i * L) m, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hm, Nat.zero_add, Nat.mod_eq_of_lt hm] at h2
  rw [h2, Nat.add_comm m]
  exact Full.eq h _ _ h1 k hk

/-- `expand_a` writes FIPS 204's `ExpandA`, entry `(i, j)` at index `i ℓ + j`,
whenever each `RejNTTPoly` finishes within the bound. -/
theorem expand_a_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (a : Slice Coeffs) (ha : a.length = K.val * L.val)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv rho.val) = some Ahat) :
    mid.mldsa.expand_a P rho a ⦃ r => r.length = a.length ∧ ∀ i < K.val, ∀ j < L.val, ∀ k < 256,
      ((r.val[i * L.val + j]!).val[layout k]!).val = ((((Ahat[i]!)[j]!)[k]!).val : ℤ) ⦄ := by
  obtain ⟨Pf, hPe⟩ := expandA_entries p b _ K.val L.val hpk hpl hLv.1 Ahat hA
  have htot : K.val * L.val ≤ 64 := by
    have := Nat.mul_le_mul hKv hLv.2
    omega
  unfold mid.mldsa.expand_a
  simp only [hK, hL, bind_ok]
  step as ⟨total, htotal⟩
  step with batches_spec h P K L hK hL hKv hLv rho total htotal b.rejNTT Pf
    (fun idx hidx => (hPe idx hidx).1) a 0#usize (by rw [ha, htotal])
    (by simp) (fun idx hidx => by simp at hidx) as ⟨r, hrl, hr⟩
  refine ⟨by rw [hrl, htotal, ha], fun i hi j hj k hk => ?_⟩
  have hidx : i * L.val + j < K.val * L.val := by
    have : (i + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  exact Entry.eq hpk hpl hA hi hj (hr _ (by rw [htotal]; exact hidx)) k hk

/-! ## What `expand_a` returns, without termination -/

/-- A longer output has at least as many candidates. -/
theorem accB_mono (M : List Byte) (a b : ℕ) (ha : a % 3 = 0) (hab : a ≤ b) :
    (accB (rind.spec.shake128 M a)).length ≤ (accB (rind.spec.shake128 M b)).length := by
  rw [← accB_extend M a b ha hab, List.length_append]
  omega

/-- `batches_spec` without a bound: whenever the loop returns. -/
theorem batches_dspec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (total : Usize) (htotal : total.val = K.val * L.val) :
    ∀ (a : Slice Coeffs), a.length = total.val →
      mid.mldsa.expand_a_loop P rho a total 0#usize ⦃ r => r.length = total.val ∧
        ∀ idx < total.val, Entry (bv rho.val) L.val idx (r.val[idx]!) ⦄div := by
  intro a hal
  unfold mid.mldsa.expand_a_loop
  refine loop_dspec (fun (x : Slice Coeffs × Usize) => x.1.length = total.val ∧ x.2.val ≤ total.val ∧
      ∀ idx < x.2.val, Entry (bv rho.val) L.val idx (x.1.val[idx]!))
    _ _ ?_ (a, 0#usize) ⟨hal, by simp, fun idx hidx => by simp at hidx⟩
  rintro ⟨a, done1⟩ ⟨hal, hd, hinv⟩
  simp only at hal hd hinv ⊢
  unfold mid.mldsa.expand_a_loop.body
  split_ifs with hlt
  · have hlt' : done1.val < total.val := hlt
    step with expand_batch_dspec h P K L hK hL hKv hLv rho done1 a done1 8#usize (by decide) (by omega) (by omega)
      as ⟨count, a1, hcount, ha1l, ha1u, ha1⟩
    step as ⟨done2, hdone2⟩
    apply (WP.dspec_ok _).mpr
    dsimp only
    refine ⟨by omega, by omega, fun idx hidx => ?_⟩
    by_cases hlo : idx < done1.val
    · rw [ha1u idx hlo]
      exact hinv idx hlo
    · have := ha1 (idx - done1.val) (by omega)
      rwa [show done1.val + (idx - done1.val) = idx by omega] at this
  · simp only [WP.dspec_ok]
    have hlt' : ¬ done1.val < total.val := hlt
    exact ⟨hal, fun idx hidx => hinv idx (by omega)⟩

/-- Finitely many entries each full have 256 candidates within one bound. -/
theorem entries_bound (rho : List Byte) (L : ℕ) : ∀ (T : ℕ),
    (∀ idx < T, ∃ p, Entry rho L idx p) → ∃ B, B % 3 = 0 ∧
      ∀ idx < T, 256 ≤ (accB (rind.spec.shake128 (seed rho L idx) B)).length
  | 0, _ => ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T + 1, h => by
    obtain ⟨B, hB3, hB⟩ := entries_bound rho L T fun idx hidx => h idx (by omega)
    obtain ⟨_, c, hc3, hc, -⟩ := h T (by omega)
    refine ⟨max B c, by omega, fun idx hidx => ?_⟩
    by_cases hlo : idx < T
    · exact le_trans (hB idx hlo) (accB_mono _ _ _ hB3 (le_max_left _ _))
    · rw [show idx = T by omega]
      exact le_trans hc (accB_mono _ _ _ hc3 (le_max_right _ _))

/-- If `expand_a` returns, each entry's `RejNTTPoly` loop finishes within some
bound on the SHAKE128 output. -/
theorem expand_a_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (rho : Std.Array U8 32#usize) (a : Slice Coeffs) (ha : a.length = K.val * L.val) :
    mid.mldsa.expand_a P rho a ⦃ r => r.length = a.length ∧ ∃ B, ∀ idx < K.val * L.val,
      256 ≤ (accB (rind.spec.shake128 (seed (bv rho.val) L.val idx) B)).length ⦄div := by
  have htot : K.val * L.val ≤ 64 := by
    have := Nat.mul_le_mul hKv hLv.2
    omega
  unfold mid.mldsa.expand_a
  simp only [hK, hL, bind_ok]
  step as ⟨total, htotal⟩
  step with batches_dspec h P K L hK hL hKv hLv rho total htotal a (by rw [ha, htotal]) as ⟨r, hrl, hr⟩
  obtain ⟨B, -, hB⟩ := entries_bound _ _ _ fun idx hidx => ⟨_, hr idx hidx⟩
  exact ⟨by rw [hrl, htotal, ha], B, fun idx hidx => hB idx (by rw [htotal]; exact hidx)⟩

/-- An `Option` `mapM` of a function defined on every element succeeds. -/
theorem mapM_isSome {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := mapM_isSome f l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

/-- `ExpandA` finishes within a bound under which each entry's `RejNTTPoly`
loop sees 256 candidates. -/
theorem expandA_of_full (p : Params) (b : Bounds) (rho : List Byte) (hl : 0 < p.ℓ)
    (hf : ∀ idx < p.k * p.ℓ, 256 ≤ (accB (rind.spec.shake128 (seed rho p.ℓ idx) b.rejNTT)).length) :
    ∃ Ahat, expandA p b rho = some Ahat := by
  unfold expandA
  refine mapM_isSome _ _ fun i hi => ?_
  rw [List.mem_range] at hi
  have hall : ∀ j ∈ List.range p.ℓ,
      (rejNTTPoly b.rejNTT (rho ++ integerToBytes j 1 ++ integerToBytes i 1)).isSome := by
    intro j hj
    rw [List.mem_range] at hj
    have hidx : i * p.ℓ + j < p.k * p.ℓ := by
      have : (i + 1) * p.ℓ ≤ p.k * p.ℓ := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h256 := hf _ hidx
    rw [seed_eq, Nat.add_comm (i * p.ℓ) j, Nat.add_mul_div_right _ _ hl, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt hj, Nat.zero_add, Nat.mod_eq_of_lt hj] at h256
    unfold rejNTTPoly
    rw [G, rejNTTLoop_eq _ [] (by simp), List.nil_append]
    simp only [accB, List.length_map, List.append_assoc] at h256
    simp [List.append_assoc, h256]
  obtain ⟨r, hr⟩ := mapM_isSome _ _ hall
  rw [hr]
  rfl

end MlDsaExpand

end rind.x86_64
