module
public import Rind.Aarch64.RsaWindow
-- armv7: public import Rind.Armv7.RsaProducts
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-! RSA's five-bit fixed window over Montgomery products and masked table gathers. armv7's copy
takes its own gather and leaves the Montgomery domain by a product, not `bignum_demont`. -/

namespace rind.aarch64
open rind.aarch64.rsa low.posint

-- COPY-BEGIN aarch64
private theorem gather_spec (z table : Slice U64) (width index : U64)
    (hk : 32 * width.val < 2 ^ 64)
    (hz : z.length = width.val) (ht : table.length = 32 * width.val) (hi : index.val < 32) :
    low.aarch64.bignum_copy_row_from_table_mux.bignum_copy_row_from_table z table 32#u64 width index ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat (rowOf table.val width.val index.val) ⦄ := by
  have ht' : table.len.val = 32 * width.val := by simpa using ht
  have hc : U64.checked_mul 32#u64 width = some (UScalar.cast .U64 table.len) := by
    have h := U64.checked_mul_bv_spec 32#u64 width
    cases he : U64.checked_mul 32#u64 width with
    | none => rw [he] at h; simp only at h; scalar_tac
    | some a =>
      rw [he] at h
      simp only at h
      congr 1
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, ht', Nat.mod_eq_of_lt (show 32 * width.val < 2 ^ UScalarTy.U64.numBits from hk)]; exact h.2.1
  unfold low.aarch64.bignum_copy_row_from_table_mux.bignum_copy_row_from_table
  split
  · change U64.checked_mul 32#u64 32#u64 = _ at hc
    simp only [low.aarch64.bignum_copy_row_from_table_32.bignum_copy_row_from_table_32,
      hc, lift, core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok]
    step*
    · apply UScalar.eq_of_val_eq; simpa using! hz
    · exact ⟨r_post, by simpa using! r_post1⟩
  · change U64.checked_mul 32#u64 16#u64 = _ at hc
    simp only [low.aarch64.bignum_copy_row_from_table_16.bignum_copy_row_from_table_16,
      hc, lift, core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok]
    step*
    · apply UScalar.eq_of_val_eq; simpa using! hz
    · exact ⟨r_post, by simpa using! r_post1⟩
  · have hz' : UScalar.cast .U64 z.len = width := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq, show z.len.val = width.val by simpa using hz,
        Nat.mod_eq_of_lt (by change width.val < 2 ^ 64; omega)]
    step as ⟨b, hb⟩
    split <;> simp only [low.aarch64.bignum_copy_row_from_table_8n.bignum_copy_row_from_table_8n,
      low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table, hc, hz', lift,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_ok] <;> step*
    all_goals exact ⟨r_post, by simpa [rowOf] using r_post1⟩

-- COPY-END aarch64
variable {N : Usize}

/-- Gathering a table row preserves its Montgomery power at the table width. -/
def MontGather (N : Usize) : Prop :=
  ∀ (z : PosInt N) (table : Slice U64) (k : Usize) (index : U64),
    k.val < 2 ^ 29 → z.used = k → k.val ≤ N.val →
    table.val.length = 32 * k.val → index.val < 32 → ∀ M R C,
    MontPow M R C index.val (rowOf table.val k.val index.val) →
    PosInt.mont_exp_in.closure.Insts.CoreOpsFunctionFnPairMut6PosIntU64Tuple.call
      (table, k) (z, index) ⦃ r => r.used = k ∧ MontPow M R C index.val (lowWords r k) ⦄

/-- The checked gather satisfies the window contract. -/
theorem mont_gather (N : Usize) : MontGather N := by
  intro z table k index hk hu hN ht hi M R C hrow
  subst k
  unfold PosInt.mont_exp_in.closure.Insts.CoreOpsFunctionFnPairMut6PosIntU64Tuple.call
    PosInt.as_mut_words low.posint.WINDOW
  step as ⟨p, _, hsl, hb⟩
  obtain ⟨s, back⟩ := p
  dsimp only at *
  step as ⟨h, hh, _⟩
  have hh' : h = 32#u64 := UScalar.eq_of_val_eq (by rw [hh]; norm_num [U64.size, U64.numBits, Nat.shiftLeft_eq])
  subst h
  step with UScalar.cast_inBounds_spec .U64 z.used (by scalar_tac) as ⟨w, hw⟩
  -- armv7: step with copy_row_spec s table w index (hsl.trans hw.symm)
  -- COPY-BEGIN aarch64
  step with gather_spec s table w index (by omega) (hsl.trans hw.symm)
  -- COPY-END aarch64
    (by rw [hw]; exact ht) hi as ⟨s', hs'l, hs'⟩
  obtain ⟨hl, -⟩ := mont_into_post z z back hb hN s' (hs'l.trans hsl)
  rw [hw] at hs'
  unfold MontPow
  rw [hl, hs']
  exact hrow

private theorem table_spec (n : PosInt N) (n0 : U64) (C : Nat)
    (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
    (hN : n.used.val ≤ N.val) (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
    (table : Slice U64) (ht : table.val.length = 32 * n.used.val)
    (hrows : ∀ j < 2, MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C j
      (rowOf table.val n.used.val j)) :
    PosInt.mont_exp_in_loop0 { start := 2#usize, «end» := 32#usize } n.words n.used n0 table n.used ⦃ r =>
      r.val.length = 32 * n.used.val ∧ ∀ j < 32,
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C j (rowOf r.val n.used.val j) ⦄ := by
  unfold PosInt.mont_exp_in_loop0
  set k := n.used
  set M := wordsNat (lowWords n k)
  set R := 2 ^ (64 * k.val)
  have hR : Nat.Coprime R M := coprime_two_pow_odd hodd _
  apply loop.spec_decr_nat (fun st => 32 - st.1.start.val)
    (fun st => 2 ≤ st.1.start.val ∧ st.1.start.val ≤ 32 ∧ st.1.end.val = 32 ∧
      st.2.length = 32 * k.val ∧
      ∀ j < st.1.start.val, MontPow M R C j (rowOf st.2.val k.val j))
  · rintro ⟨it, pw⟩ ⟨hs, hse, he, hpl, hrows⟩
    simp only at hs hse he hpl hrows ⊢
    unfold PosInt.mont_exp_in_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      set i := it.start
      have hi : (i.val + 1) * k.val ≤ 32 * k.val := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hi
      have hmax : 32 * k.val ≤ Usize.max := by rw [← hpl]; exact pw.property
      step as ⟨i1, hik⟩
      step as ⟨dn, rs, back, hd1, hd2, hd3, _, hback⟩
      step as ⟨i2, hi2⟩
      have hrest : k.val ≤ rs.length := by omega
      have hnew : ∀ s3 : Slice U64, s3.length = k.val → ∀ sback : Slice U64 → Slice U64,
          (∀ s', (sback s').val = rs.val.setSlice! 0 s'.val) →
          MontPow M R C i.val s3.val →
          (back (dn, sback s3)).length = 32 * k.val ∧
            ∀ j < it'.start.val, MontPow M R C j (rowOf (back (dn, sback s3)).val k.val j) := by
        intro s3 hs3 sback hsback hpow
        have hsl : (sback s3).length = pw.length - i1.val := by
          simp only [Slice.length, hsback, List.length_setSlice!]; exact hd2
        obtain ⟨hbv, hbl⟩ := hback dn (sback s3) hd1 hsl
        refine ⟨by rw [hbl, hpl], fun j hj => ?_⟩
        rw [hbv, hd3, hik, hsback]
        have hp : i.val * k.val ≤ pw.length := by omega
        exact extend_rows hrows hp hrest hs3 hpow j (by omega)
      have readRow : ∀ j < i.val, ∀ s : Slice U64, ∀ a b : Nat, a = j * k.val → b = a + k.val →
          s.val = dn.val.slice a b → MontPow M R C j s.val := by
        intro j hj s a b ha hb hv
        have hjk : j * k.val + k.val ≤ i.val * k.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        rw [hv, List.slice, hb, Nat.add_sub_cancel_left, ha, hd3]
        change MontPow M R C j (rowOf (pw.val.take i1.val) k.val j)
        rw [rowOf_take _ _ _ _ (by omega)]
        exact hrows j hj
      split
      · rename_i h0
        have hev : i.val % 2 = 0 := by rw [← hi2]; exact h0
        step as ⟨sz, sback, _, hsz, hsback⟩
        step as ⟨j, hj⟩
        have hhalf : j.val * k.val + k.val ≤ i.val * k.val := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        step as ⟨a, ha⟩
        step as ⟨j1, hj1⟩
        have hend : j1.val * k.val = a.val + k.val := by rw [hj1, Nat.succ_mul, ha]
        step as ⟨b, hb⟩
        step as ⟨x, hx, hxl⟩
        have hp := readRow j.val (by omega) x a.val b.val ha (by omega) hx
        unfold PosInt.as_words
        step as ⟨m, hm, hml⟩
        · simpa using hN
        have hm' : m.val = lowWords n k := by simp [hm, lowWords]
        have hargs : MontArgs x.val x.val m.val n0 := by
          rw [hm']
          have hxl' : x.val.length = k.val := by change x.length = _; omega
          unfold MontArgs
          rw [lowWords_length _ hN]
          exact ⟨hxl', hxl', hk2, by omega, hodd, hn0, hp.1, hp.1⟩
        step with hP.2 sz x m n0 hml hsz hargs as ⟨s3, hs3⟩
        rw [hm'] at hs3
        obtain ⟨hl, hN', hv⟩ := hs3
        rw [lowWords_length _ hN] at hl hv
        have hp' := mont_exp_sqr hR hp.2 hv
        rw [show 2 * j.val = i.val by omega] at hp'
        obtain ⟨hl', hr⟩ := hnew s3 hl sback hsback ⟨hN', hp'⟩
        exact ⟨by omega, by omega, by rw [hen]; exact he, hl', hr, by omega⟩
      · step as ⟨sz, sback, _, hsz, hsback⟩
        step as ⟨j, hj⟩
        have hprev : j.val * k.val + k.val = i.val * k.val := by
          rw [← Nat.succ_mul, show j.val.succ = i.val by omega]
        step as ⟨a, ha⟩
        step as ⟨x, hx, hxl⟩
        have hp := readRow j.val (by omega) x a.val i1.val ha (by omega) hx
        have h2 : 2 * k.val ≤ i.val * k.val := Nat.mul_le_mul_right _ hs
        step as ⟨b, hb⟩
        step as ⟨y, hy, hyl⟩
        have hq := readRow 1 (by omega) y k.val b.val (by simp) (by omega) hy
        unfold PosInt.as_words
        step as ⟨m, hm, hml⟩
        · simpa using hN
        have hm' : m.val = lowWords n k := by simp [hm, lowWords]
        have hargs : MontArgs x.val y.val m.val n0 := by
          rw [hm']
          unfold MontArgs
          rw [lowWords_length _ hN]
          exact ⟨by change x.length = _; omega, by change y.length = _; omega,
            hk2, by omega, hodd, hn0, hp.1, hq.1⟩
        step with hP.1 sz x y m n0 hml hsz hargs as ⟨s3, hs3⟩
        rw [hm'] at hs3
        obtain ⟨hl, hN', hv⟩ := hs3
        rw [lowWords_length _ hN] at hl hv
        have hp' := mont_exp_add hR hp.2 hq.2 hv
        rw [show j.val + 1 = i.val by omega] at hp'
        obtain ⟨hl', hr⟩ := hnew s3 hl sback hsback ⟨hN', hp'⟩
        exact ⟨by omega, by omega, by rw [hen]; exact he, hl', hr, by omega⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', _⟩
      subst ho'
      simp only [WP.spec_ok]
      exact ⟨hpl, fun j hj => hrows j (by omega)⟩
  · exact ⟨by simp, by simp, rfl, ht, hrows⟩

section windows

variable (n : PosInt N) (n0 : U64) (C : Nat)
  (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
  (hN : n.used.val ≤ N.val) (hodd : wordsNat (lowWords n n.used) % 2 = 1)
  (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
include hP hk2 hk29 hN hodd hn0

private theorem square_pow (x out : PosInt N) (t : Nat)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C t (lowWords x n.used)) :
    PosInt.mont_sqr_into x out n n0 ⦃ r =>
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C (2 * t) (lowWords r n.used) ⦄ := by
  apply WP.spec_mono (mont_sqr_into_spec x out n n0 hP hN
    (mont_args_of x x n n0 hN hk2 hk29 hodd hn0 hx.1 hx.1))
  rintro r ⟨-, ⟨-, hlt, hv⟩, -⟩
  rw [lowWords_length _ hN] at hv
  exact ⟨hlt, mont_exp_sqr (coprime_two_pow_odd hodd _) hx.2 hv⟩

/-- Each iteration squares twice, returning the result to the original buffer. -/
private theorem pairs_spec (x spare : PosInt N) (t : Nat)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C t (lowWords x n.used)) :
    PosInt.mont_exp_in_loop1_loop0 { start := 0#usize, «end» := 2#usize } n.words n.used n0 x spare ⦃ r =>
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C (16 * t) (lowWords r.1 n.used) ⦄ := by
  unfold PosInt.mont_exp_in_loop1_loop0
  apply loop.spec_decr_nat (fun st => 2 - st.1.start.val)
    (fun st => st.1.start.val ≤ 2 ∧ st.1.end.val = 2 ∧
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C
        (4 ^ st.1.start.val * t) (lowWords st.2.1 n.used))
  · rintro ⟨it, a, b⟩ ⟨hs, he, ha⟩
    simp only at hs he ha ⊢
    unfold PosInt.mont_exp_in_loop1_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only
      step with square_pow n n0 C hP hk2 hk29 hN hodd hn0 a b _ ha as ⟨b', hb⟩
      step with square_pow n n0 C hP hk2 hk29 hN hodd hn0 b' a _ hb as ⟨a', ha'⟩
      refine ⟨by omega, by rw [hen]; exact he, ?_, by omega⟩
      rw [hst, pow_succ, show 4 ^ it.start.val * 4 * t = 2 * (2 * (4 ^ it.start.val * t)) by ring]
      exact ha'
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, _⟩
      subst ho
      simp only [WP.spec_ok]
      rw [show it.start.val = 2 by omega] at ha
      exact ha
  · exact ⟨by simp, rfl, by simpa using hx⟩

/-- At a window boundary the accumulator represents the exponent prefix above `lsb`. -/
private theorem windows_spec (gather : MontGather N) (e : PosInt N) (he : e.used.val ≤ N.val)
    (table : Slice U64) (ht : table.val.length = 32 * n.used.val)
    (hrows : ∀ j < 32, MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C j
      (rowOf table.val n.used.val j))
    (term accum spare : PosInt N) (lsb : Usize) (hu : term.used = n.used) (ha : accum.used = n.used)
    (h5 : lsb.val % 5 = 0) (hle : lsb.val ≤ 64 * e.used.val)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C
      (wordsNat (lowWords e e.used) / 2 ^ lsb.val) (lowWords accum n.used)) :
    PosInt.mont_exp_in_loop1 e.words e.used n.words n.used n0 table n.used term accum spare lsb ⦃ r =>
      r.used = n.used ∧ MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C
        (wordsNat (lowWords e e.used)) (lowWords r n.used) ⦄ := by
  unfold PosInt.mont_exp_in_loop1
  set E := wordsNat (lowWords e e.used)
  set M := wordsNat (lowWords n n.used)
  set R := 2 ^ (64 * n.used.val)
  apply loop.spec_decr_nat (fun st => st.2.2.2.val)
    (fun st => st.1.used = n.used ∧ st.2.1.used = n.used ∧ st.2.2.2.val % 5 = 0 ∧
      st.2.2.2.val ≤ 64 * e.used.val ∧ MontPow M R C (E / 2 ^ st.2.2.2.val) (lowWords st.2.1 n.used))
  · rintro ⟨tm, a, sp, l⟩ ⟨hu, ha, h5, hle, hx⟩
    simp only at hu ha h5 hle hx ⊢
    unfold PosInt.mont_exp_in_loop1.body low.posint.WINDOW
    split
    · rename_i hpos
      have : 0 < l.val := by simpa using hpos
      step as ⟨l', hl⟩
      step as ⟨two, htwo⟩
      have : two = 2#usize := UScalar.eq_of_val_eq htwo
      subst two
      step with pairs_spec n n0 C hP hk2 hk29 hN hodd hn0 a sp _ hx as ⟨a', sp', hp⟩
      step with square_pow n n0 C hP hk2 hk29 hN hodd hn0 a' sp' _ hp as ⟨sp'', hs⟩
      unfold PosInt.as_words
      step as ⟨s, hsv, hsl⟩
      have hs' : s.val = lowWords e e.used := by simp [hsv, lowWords]
      step with bits_spec s l' 5#usize (by simp) (by simp) (by simp [hsl]; omega) as ⟨b, hb⟩
      rw [hs'] at hb
      have hb32 : b.val < 32 := by rw [hb]; exact Nat.mod_lt _ (by norm_num)
      step with gather tm table n.used b hk29 hu hN ht hb32 M R C (hrows _ hb32) as ⟨tm', ht', hr⟩
      step with mont_mul_into_spec sp'' tm' a' n n0 hP hN
        (mont_args_of sp'' tm' n n0 hN hk2 hk29 hodd hn0 hs.1 hr.1) as ⟨a'', hau, hp', _⟩
      have hv := hp'.2.2
      rw [lowWords_length _ hN] at hv
      have hexp : E / 2 ^ l'.val = 2 * (16 * (E / 2 ^ l.val)) + b.val := by
        change b.val = E / 2 ^ l'.val % 2 ^ 5 at hb
        rw [hb, show l.val = l'.val + 5 by omega, pow_add, ← Nat.div_div_eq_div_mul,
          show (2 : Nat) ^ 5 = 32 by rfl]
        have := Nat.div_add_mod (E / 2 ^ l'.val) 32
        omega
      refine ⟨ht', hau, by omega, by omega, ⟨hp'.2.1, ?_⟩, by omega⟩
      rw [hexp]
      exact mont_exp_add (coprime_two_pow_odd hodd _) hs.2 hr.2 hv
    · rename_i hzero
      rw [show l.val = 0 by simp at hzero; omega, pow_zero, Nat.div_one] at hx
      simp only [WP.spec_ok]
      exact ⟨ha, hx⟩
  · exact ⟨hu, ha, h5, hle, hx⟩

end windows

/-- Fixed-window exponentiation at any supported Montgomery width, in a table of 32 rows.
The empty exponent returns the supplied Montgomery one unchanged. -/
theorem posint_mont_exp_in_spec (gather : MontGather N) (self one e n : PosInt N) (n0 : U64) (C : Nat)
    (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
    (hmax : 32 * n.used.val ≤ Usize.max) (hN : n.used.val ≤ N.val)
    (he : e.used.val ≤ N.val) (hel : 64 * e.used.val ≤ Usize.max)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 1 (lowWords self n.used))
    (hu : one.used = n.used)
    (hone : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 0 (lowWords one n.used))
    (tb : Slice U64) (hv : tb.length = 32 * n.used.val) :
    PosInt.mont_exp_in self one e n n0 tb ⦃ r => r.1.used = n.used ∧
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C (wordsNat (lowWords e e.used))
        (lowWords r.1 n.used) ⦄ := by
  unfold PosInt.mont_exp_in low.posint.WINDOW
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only at ho
    have he0 : e.used.val = 0 := by omega
    simp only [WP.spec_ok, he0, lowWords, List.take_zero, wordsNat_nil]
    exact ⟨hu, hone⟩
  | some top =>
    simp only at ho
    obtain ⟨_, htop, _⟩ := ho
    unfold PosInt.as_words_with_len_of
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := n.used } tb
      (by simp only; omega) as ⟨s, back, _, hsl, hb⟩
    step as ⟨a, hav, hal⟩
    step as ⟨s', hs'⟩
    subst s'
    step as ⟨k2, hk2'⟩
    have hb1 : (back a).length = 32 * n.used.val := by
      simp only [Slice.length, hb, List.length_setSlice!]; exact hv
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := n.used, «end» := k2 } (back a) (by simp only [UScalar.le_equiv]; omega)
      (by simp only; omega) as ⟨s1, back1, _, hs1l, hb'⟩
    step as ⟨b, hbv, hbl⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 s1 b
      (by rw [hs1l, hbl]; omega) as ⟨s2, hs2⟩
    subst s2
    step as ⟨height, hh, _⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    have : height = 32#usize := by
      apply UScalar.eq_of_val_eq
      rw [hh, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
      rfl
    subst height
    have hrows : ∀ j < 2, MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C j
        (rowOf (back1 b).val n.used.val j) := by
      intro j hj
      have ha : a.val = lowWords one n.used := by simp [hav, lowWords]
      have hb2 : b.val = lowWords self n.used := by simp [hbv, lowWords]
      have ha' : a.val.length = n.used.val := hal
      have hb2' : b.val.length = n.used.val := hbl
      have hv' : tb.val.length = 32 * n.used.val := hv
      have hb1' : (back a).val.length = 32 * n.used.val := hb1
      rw [hb', Slice.setSlice!_val]
      rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
      · simp only [rowOf, Nat.zero_mul, List.drop_zero]
        rw [take_setSlice_le _ _ _ _ le_rfl (by omega), hb, ← ha', take_setSlice_zero _ _ (by omega), ha', ha]
        exact hone
      · simp only [rowOf, Nat.one_mul]
        rw [← hb2', rowOf_setSlice _ _ _ (by omega), hb2', hb2]
        exact hx
    have ht : (back1 b).val.length = 32 * n.used.val := by
      rw [hb', Slice.setSlice!_val, List.length_setSlice!]; exact hb1
    step with table_spec n n0 C hP hk2 hk29 hN hodd hn0 (back1 b) ht hrows as ⟨table, htl, rows⟩
    unfold PosInt.zero
    simp only [bind_ok]
    step as ⟨accum, hac⟩
    subst accum
    step as ⟨m, hm⟩
    step as ⟨lsb, hl⟩
    unfold PosInt.as_words
    step as ⟨s, hsv, hsl⟩
    step as ⟨t, ht'⟩
    step as ⟨w, hw⟩
    have hsum : lsb.val + w.val = 64 * e.used.val := by omega
    step with bits_spec s lsb w (by omega) (by omega) (by omega) as ⟨idx, hidx⟩
    have hi32 : idx.val < 32 := by
      rw [hidx]
      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (show 2 ^ w.val ≤ 2 ^ 5 from Nat.pow_le_pow_right (by decide) (by omega))
    have hs : s.val = lowWords e e.used := by simp [hsv, lowWords]
    have hv' : idx.val = wordsNat (lowWords e e.used) / 2 ^ lsb.val := by
      rw [hidx, ← hs]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm, hsum, ← hsl]
      exact wordsNat_lt' s.val
    let zero : PosInt N := { n with words := Array.repeat N 0#u64 }
    step with gather zero table n.used idx hk29 rfl hN htl hi32 _ _ C (rows _ hi32) as ⟨acc, hu', hp⟩
    rw [hv'] at hp
    step with windows_spec n n0 C hP hk2 hk29 hN hodd hn0 gather e he table htl rows zero acc zero lsb rfl hu'
      (by omega) (by omega) hp as ⟨r, hru, hr⟩
    exact ⟨hru, hr⟩

/-- `mont_exp` takes its table on the stack for up to 32 words, and on the heap above. -/
theorem posint_mont_exp_spec (gather : MontGather N) (self one e n : PosInt N) (n0 : U64) (C : Nat)
    (hP : MontProducts n.used.val) (hk2 : 2 ≤ n.used.val) (hk29 : n.used.val < 2 ^ 29)
    (hmax : 32 * n.used.val ≤ Usize.max) (hN : n.used.val ≤ N.val)
    (he : e.used.val ≤ N.val) (hel : 64 * e.used.val ≤ Usize.max)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 1 (lowWords self n.used))
    (hu : one.used = n.used)
    (hone : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 0 (lowWords one n.used)) :
    PosInt.mont_exp self one e n n0 ⦃ r => r.used = n.used ∧
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C (wordsNat (lowWords e e.used))
        (lowWords r n.used) ⦄ := by
  unfold PosInt.mont_exp low.posint.STACK_WORDS low.posint.WINDOW
  have hlen' : ∀ len : Usize, len.val = n.used.val <<< 5 % Usize.size → len.val = 32 * n.used.val := by
    intro len h
    rw [h, Nat.shiftLeft_eq, Nat.mul_comm, show (2 : Nat) ^ 5 = 32 by rfl, Nat.mod_eq_of_lt (by scalar_tac)]
  split
  · rename_i h32
    have h32' : n.used.val ≤ 32 := h32
    step as ⟨len, hlen, _⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    have hl := hlen' len hlen
    step as ⟨s, back, hs, hsl, hb⟩
    step with posint_mont_exp_in_spec gather self one e n n0 C hP hk2 hk29 hmax hN he hel hodd hn0 hx hu hone
      s (by rw [hsl, hl]) as ⟨r, room, hru, hr⟩
    exact ⟨hru, hr⟩
  · step as ⟨len, hlen, _⟩
    · cases System.Platform.numBits_eq <;> simp [*]
    have hl := hlen' len hlen
    step with alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 len rfl as ⟨v, _, hvl⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    step with posint_mont_exp_in_spec gather self one e n n0 C hP hk2 hk29 hmax hN he hel hodd hn0 hx hu hone
      v.slice (hvl.trans hl) as ⟨r, room, hru, hr⟩
    -- armv7: simp only [low.generic.zeroise.zeroise, bind_ok, WP.spec_ok]
    -- COPY-BEGIN aarch64
    simp only [rind.aarch64.rsa.low.generic.zeroise.zeroise, bind_ok, WP.spec_ok]
    -- COPY-END aarch64
    exact ⟨hru, hr⟩

-- COPY-BEGIN aarch64
/-- The Arm implementation leaves the Montgomery domain through s2n-bignum's
`bignum_demont`. Its input slice must have the modulus's width. -/
theorem from_montgomery_spec (self n : PosInt N) (hu : self.used = n.used)
    (hk : n.used.val ≤ N.val) (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hM1 : 1 < wordsNat (lowWords n n.used)) (C t : Nat)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C t (lowWords self n.used)) :
    PosInt.from_montgomery self n ⦃ r => r.used = n.used ∧
      wordsNat (lowWords r n.used) = C ^ t % wordsNat (lowWords n n.used) ⦄ := by
  unfold PosInt.from_montgomery PosInt.as_mut_words PosInt.as_words PosInt.zero
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨a, ha, hal⟩
  step as ⟨m, hm, hml⟩
  step with bignum_demont_spec s a m (by rw [hal, hu, x_post1]) (by rw [hml, x_post1]) as ⟨r, hl, hr⟩
  obtain ⟨hv, -⟩ := mont_into_post ({ n with words := Array.repeat N 0#u64 } : PosInt N) n back
    x_post2 hk r (by rw [hl, x_post1])
  have ha' : a.val = lowWords self n.used := by simp [ha, lowWords, hu]
  have hm' : m.val = lowWords n n.used := by simp [hm, lowWords]
  rw [ha', hm', x_post1] at hr
  obtain ⟨i, -, hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime (coprime_two_pow_odd hodd (64 * n.used.val)) hM1
  rw [hv, hr hodd i (by rw [hi, Nat.mod_eq_of_lt hM1])]
  refine (hx.2.mul_left i).trans ?_
  rw [show i * (C ^ t * 2 ^ (64 * n.used.val)) = C ^ t * (2 ^ (64 * n.used.val) * i) by ring]
  unfold Nat.ModEq
  rw [Nat.mul_mod, hi, mul_one, Nat.mod_mod]

-- COPY-END aarch64
end rind.aarch64
