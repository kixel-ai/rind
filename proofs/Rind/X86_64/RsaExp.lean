module
public import Rind.X86_64.Generated.Power5
public import Rind.X86_64.Generated.Powerx5
public import Rind.X86_64.RsaGather
public import Rind.X86_64.RsaWindow
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA's fixed-window exponentiation on x86_64

`low::x86_64::mont_exp` raises `x` to `e` in the Montgomery domain by a
5-bit fixed window over a table of the 32 powers of `x`, gathering each
window's entry by reading every row. `mont_exp_by_spec` covers every CPU
tier from two words below 2^29, with the power5 bound of 2^27 on multiples
of eight. Each row has a four-word aligned stride. Only its first `k` words
enter a product. With BMI2 and ADX at 16 and 32 words, and at all widths
indivisible by eight, the loop uses `MontProducts` and the proven gather.
Otherwise the translated `power5_table` interleaves the powers for
`bn_power5` or `bn_powerx5`. These keep only a congruence until the final
product by Montgomery one reduces the result.
-/

namespace rind.x86_64

open rind.x86_64.rsa

/-! ## The interleaved power table -/

/-- The Rust dispatcher checks the width and both lengths, then uses the
accelerated routine exactly when both feature checks return tokens. The
generated System V bindings include the masked seventh argument on the stack. -/
@[step]
theorem power5_spec (hcpu : ∃ t, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok t)
    (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row) (m : Slice U64) (n0 i : U64)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hz : z.length = m.length) (ht : table.length = m.length)
    (h8 : 8 ≤ m.length) (h0 : m.length % 8 = 0) (hbig : m.length < 2 ^ 27)
    (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0) :
    low.x86_64.mont_exp.power5 z table m n0 i adx ⦃ r => r.length = m.length ∧
      wordsNat r.val * (2 ^ (64 * m.length)) ^ 32 % wordsNat m.val =
        wordsNat z.val ^ 32 * wordsNat (column table.val (i.val % 32)) % wordsNat m.val ⦄ := by
  obtain ⟨t, htkn⟩ := hcpu
  have hd : core.num.Usize.is_multiple_of m.len 8#usize = ok true := by
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    simpa [Slice.len_val] using h0
  have hi : i.val % 32 < 32 := Nat.mod_lt _ (by decide)
  have base := power5_spec_generated z table m n0 i hz ht h8 h0 hbig (lowWordInverse hn0) hi
  have accel := fun token => powerx5_spec_generated z table m n0 i token hz ht h8 h0
    (lt_trans hbig (by norm_num)) (lowWordInverse hn0) hi
  have hz' : z.len = m.len := by scalar_tac
  have ht' : table.len = m.len := by scalar_tac
  have hk : m.len ≥ 8#usize := by scalar_tac
  unfold low.x86_64.mont_exp.power5
  simp only [hd, htkn, bind_ok, massert, hk, hz', ht', ↓reduceIte]
  step as ⟨bound, hb, _⟩
  · rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hb' : bound.val = 2 ^ 27 := by
    rw [hb]
    rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt]
    cases System.Platform.numBits_eq <;> norm_num [Usize.size, Usize.numBits, *]
  have lt : m.len < bound := by scalar_tac
  simp only [lt, ↓reduceIte, bind_ok]
  cases adx with
  | none => simpa only [hz] using base
  | some _ =>
    cases t with
    | none => simpa only [hz] using base
    | some token => simpa only [hz] using accel token

/-- The active words of a power, excluding alignment padding. -/
def rowOfStride (l : List U64) (w k j : Nat) : List U64 := (l.drop (j * w)).take k

private theorem prefix_row (l : List U64) (w k j n : Nat) (h : j * w + k ≤ n) :
    rowOfStride (l.take n) w k j = rowOfStride l w k j := by
  simp only [rowOfStride, List.drop_take, List.take_take, Nat.min_eq_left (show k ≤ n - j * w by omega)]

private theorem extend_stride {M R C i w k : Nat} {pw rest s : List U64}
    (hw : k ≤ w) (hrows : ∀ j < i, MontPow M R C j (rowOfStride pw w k j))
    (hp : i * w ≤ pw.length) (hr : k ≤ rest.length)
    (hs : s.length = k) (hpow : MontPow M R C i s) :
    ∀ j < i + 1, MontPow M R C j (rowOfStride (pw.take (i * w) ++ rest.setSlice! 0 s) w k j) := by
  intro j hj
  have hl : (pw.take (i * w)).length = i * w := by rw [List.length_take, Nat.min_eq_left hp]
  by_cases hji : j < i
  · have h : j * w + k ≤ i * w := by
      have := Nat.mul_le_mul_right w hji
      rw [Nat.succ_mul] at this
      omega
    have he : rowOfStride (pw.take (i * w) ++ rest.setSlice! 0 s) w k j =
        rowOfStride (pw.take (i * w)) w k j := by
      simp only [rowOfStride, List.drop_append, List.take_append, List.length_drop, hl,
        Nat.sub_eq_zero_of_le (show k ≤ i * w - j * w by omega), List.take_zero, List.append_nil]
    rw [he, prefix_row _ _ _ _ _ h]
    exact hrows j hji
  · have : j = i := by omega
    subst j
    rw [rowOfStride, List.drop_append, hl, List.drop_eq_nil_of_le (by omega), List.nil_append,
      Nat.sub_self, List.drop_zero, ← hs, take_setSlice_zero _ _ (by omega)]
    exact hpow

section transpose
open low.x86_64.mont_exp

/-- The first `i` powers and the first `j` words of the next power have been copied. -/
private def Copied (pw : List U64) (w i j : Nat) (t : List Row) : Prop :=
  ∀ p q, (p < i ∨ p = i ∧ q < j) → ∀ h : q < t.length,
    t[q].val.getD p 0#u64 = pw.getD (p * w + q) 0#u64

private theorem copy_power (powers : Slice U64) (w k i : Usize) (table : alloc.vec.Vec Row)
    (hw : k.val ≤ w.val) (hp : powers.length = 32 * w.val) (hi : i.val < 32)
    (ht : table.length = k.val) (hc : Copied powers.val w.val i.val 0 table.val) :
    power5_table_loop0_loop0 { start := 0#usize, «end» := k } powers w table i ⦃ t =>
      t.length = k.val ∧ Copied powers.val w.val (i.val + 1) 0 t.val ⦄ := by
  unfold power5_table_loop0_loop0
  apply loop.spec_decr_nat (fun st => k.val - st.1.start.val)
    (fun st => st.1.start.val ≤ k.val ∧ st.1.end = k ∧ st.2.length = k.val ∧
      Copied powers.val w.val i.val st.1.start.val st.2.val)
  · rintro ⟨it,t⟩ ⟨hj,he,hl,hcopy⟩
    dsimp only at *
    unfold power5_table_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hs,hen⟩
      subst o
      simp only
      have hb : i.val * w.val + it.start.val < powers.length := by
        have : (i.val + 1) * w.val ≤ 32 * w.val := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at this
        rw [he] at hlt
        omega
      have hmax : powers.length ≤ Usize.max := powers.property
      rw [he] at hlt
      step as ⟨off,hoff⟩
      step as ⟨idx,hidx⟩
      step as ⟨word,hword⟩
      step as ⟨row,back,hrow,hback⟩
      step as ⟨a,ha⟩
      subst back row a
      refine ⟨by omega, hen.trans he, by rw [alloc.vec.Vec.set_length, hl], ?_, by omega⟩
      intro p q hpq hq
      simp only [alloc.vec.Vec.set_val_eq, List.length_set] at hq ⊢
      by_cases hqj : q = it.start.val
      · subst q
        rw [List.getElem_set_self, Array.set_val_eq]
        by_cases hpi : p = i.val
        · subst p
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; exact hi),
            List.getD_eq_getElem?_getD, ← hoff, ← hidx, List.getElem?_eq_getElem (by
              change idx.val < powers.length; omega)]
          exact hword
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getD_eq_getElem?_getD]
          exact hcopy p _ (by omega) _
      · rw [List.getElem_set_ne (by omega)]
        exact hcopy p _ (by omega) _
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
      subst o
      simp only [WP.spec_ok]
      refine ⟨hl, fun p q hpq hq => hcopy p q ?_ hq⟩
      change q < t.length at hq
      rw [he] at hlt
      omega
  · exact ⟨by simp, rfl, ht, hc⟩

/-- Each interleaved column is exactly the active prefix of one padded row. -/
theorem power5_table_spec (powers : Slice U64) (w k : Usize)
    (hw : k.val ≤ w.val) (hp : powers.length = 32 * w.val) :
    power5_table powers w k ⦃ t => t.length = k.val ∧
      ∀ p < 32, column t.val p = rowOfStride powers.val w.val k.val p ⦄ := by
  unfold power5_table
  step with alloc.vec.from_elem_global_spec Row.Insts.CoreCloneClone _ k rfl as ⟨table,_,ht⟩
  unfold power5_table_loop0
  apply loop.spec_decr_nat (fun st => 32 - st.1.start.val)
    (fun st => st.1.start.val ≤ 32 ∧ st.1.end.val = 32 ∧ st.2.length = k.val ∧
      Copied powers.val w.val st.1.start.val 0 st.2.val)
  · rintro ⟨it,t⟩ ⟨hi,he,hl,hcopy⟩
    dsimp only at *
    unfold power5_table_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hs,hen⟩
      subst o
      simp only
      step with copy_power powers w k it.start t hw hp (by omega) hl hcopy as ⟨t',hl',hc'⟩
      exact ⟨by omega, by rw [hen, he], hl', by rw [hs]; exact hc', by omega⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
      subst o
      simp only [WP.spec_ok]
      refine ⟨hl, fun p h32 => ?_⟩
      have hb : (p + 1) * w.val ≤ 32 * w.val := Nat.mul_le_mul_right _ h32
      rw [Nat.succ_mul] at hb
      have htl : t.val.length = k.val := hl
      have hpl : powers.val.length = 32 * w.val := hp
      apply List.ext_getElem
      · simp only [column, List.length_map, rowOfStride, List.length_take, List.length_drop]; omega
      · intro q hq hq'
        simp only [column, List.length_map] at hq
        simp only [column, List.getElem_map, rowOfStride, List.getElem_take, List.getElem_drop]
        rw [hcopy p q (by omega) hq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
  · exact ⟨by simp, rfl, ht, fun p q h => by simp at h⟩

end transpose

section table
variable (x m : Slice U64) (n0 : U64) (C : Nat)

theorem mont_exp_in_loop0_spec (k w : Usize) (hP : MontProducts m.length) (hk : k.val = m.length)
    (hw : k.val ≤ w.val) (hk2 : 2 ≤ k.val) (hk29 : k.val < 2 ^ 29) (hodd : wordsNat m.val % 2 = 1)
    (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0) (hxl : x.length = k.val)
    (hx : MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C 1 x.val)
    (iter : core.ops.range.Range Usize) (powers : Slice U64)
    (hpl : powers.length = 32 * w.val) (hs : 2 ≤ iter.start.val) (hse : iter.start.val ≤ 32)
    (he : iter.end.val = 32)
    (hrows : ∀ j < iter.start.val,
      MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C j (rowOfStride powers.val w.val k.val j)) :
    low.x86_64.mont_exp.mont_exp_in_loop0 iter x m n0 k w powers ⦃ r =>
      r.length = 32 * w.val ∧
        ∀ j < 32, MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C j (rowOfStride r.val w.val k.val j) ⦄ := by
  unfold low.x86_64.mont_exp.mont_exp_in_loop0
  apply loop.spec_decr_nat (fun st => 32 - st.1.start.val)
    (fun st => 2 ≤ st.1.start.val ∧ st.1.start.val ≤ 32 ∧ st.1.end.val = 32 ∧
      st.2.length = 32 * w.val ∧
      ∀ j < st.1.start.val,
        MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C j (rowOfStride st.2.val w.val k.val j))
  · rintro ⟨it, pw⟩ ⟨hs, hse, he, hpl, hrows⟩
    simp only at hs hse he hpl hrows ⊢
    unfold low.x86_64.mont_exp.mont_exp_in_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      set i := it.start with hi
      set M := wordsNat m.val
      set R := 2 ^ (64 * k.val)
      have hR : Nat.Coprime R M := coprime_two_pow_odd hodd _
      have hkm : m.val.length = k.val := hk.symm
      have hpl' : pw.val.length = 32 * w.val := hpl
      have hiw : i.val * w.val ≤ 32 * w.val := Nat.mul_le_mul_right _ (by omega)
      have hmax : 32 * w.val ≤ Usize.max := by rw [← hpl]; exact pw.property
      step as ⟨i1, hi1⟩
      step as ⟨dn, rs, back, hd1, hd2, hd3, hd4, hback⟩
      step as ⟨i2, hi2⟩
      have hik : i1.val = i.val * w.val := hi1
      have hrest : k.val ≤ rs.length := by
        rw [hd2]; simp only [Slice.length] at hpl ⊢
        have : (i.val + 1) * w.val ≤ 32 * w.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this; omega
      -- The new row `i`, of `k` words, and the rows below it, as they were.
      have hnew : ∀ s3 : Slice U64, s3.length = k.val → ∀ sback : Slice U64 → Slice U64,
          (∀ s', (sback s').val = rs.val.setSlice! 0 s'.val) →
          MontPow M R C i.val s3.val →
          (back (dn, sback s3)).length = 32 * w.val ∧
            ∀ j < it'.start.val, MontPow M R C j (rowOfStride (back (dn, sback s3)).val w.val k.val j) := by
        intro s3 hs3 sback hsback hpow
        have hsl : (sback s3).length = pw.length - i1.val := by
          simp only [Slice.length, hsback, List.length_setSlice!]; exact hd2
        obtain ⟨hbv, hbl⟩ := hback dn (sback s3) hd1 hsl
        refine ⟨by rw [hbl, hpl], fun j hj => ?_⟩
        rw [hbv, hd3, hik, hsback]
        exact extend_stride hw hrows (by omega) hrest hs3 hpow j (by omega)
      split
      · -- An even power squares its half.
        rename_i h0
        have hev : i.val % 2 = 0 := by rw [← hi2]; exact h0
        step as ⟨sz, sback, hsz1, hsz2, hsback⟩
        step as ⟨i3, hi3⟩
        have hhalf : i3.val * w.val + k.val ≤ i.val * w.val := by
          rw [hi3]
          have : (i.val / 2 + 1) * w.val ≤ i.val * w.val := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        have hi3w : i3.val * w.val ≤ 32 * w.val := by omega
        step as ⟨i4, hi4⟩
        have hi4d : i4.val ≤ dn.length := by rw [hi4, hd1, hik]; omega
        step as ⟨s1, hs1v, hs1l⟩
        have hks1 : k.val ≤ s1.length := by rw [hs1l, hd1, hi4, hik]; omega
        step as ⟨s2, hs2v, hs2l⟩
        have hs2 : s2.val = rowOfStride pw.val w.val k.val (i.val / 2) := by
          have e1 : s1.val = dn.val.drop i4.val := hs1v
          rw [hs2v, List.slice_zero_j, e1, hd3, show i4.val = i.val / 2 * w.val by rw [hi4, hi3]]
          have h2 : (i.val / 2 + 1) * w.val ≤ i.val * w.val := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2
          exact prefix_row pw.val w.val k.val (i.val / 2) i1.val (by rw [hik]; omega)
        have hhp := hrows (i.val / 2) (by omega)
        rw [← hs2] at hhp
        have hs2l' : s2.val.length = m.val.length := by rw [hkm]; exact hs2l
        have hargs : MontArgs s2.val s2.val m.val n0 :=
          ⟨hs2l', hs2l', by omega, by omega, hodd, hn0, hhp.1⟩
        step with hP.2 sz s2 m n0 rfl (by rw [hsz2, hk]) hargs as ⟨s3, hs3⟩
        obtain ⟨hs3l, hs3N, hs3v⟩ := hs3
        rw [hkm] at hs3v hs3l
        have hpow : MontPow M R C i.val s3.val := ⟨hs3N, by
          have := mont_exp_sqr hR hhp.2 hs3v
          rwa [show 2 * (i.val / 2) = i.val by omega] at this⟩
        obtain ⟨hl, hr⟩ := hnew s3 hs3l sback hsback hpow
        exact ⟨by omega, by omega, by rw [hen]; exact he, hl, hr, by omega⟩
      · -- An odd one multiplies the one below it by `x`.
        rename_i h0
        have h0' : i2.val ≠ 0 := h0
        have hodd' : i.val % 2 = 1 := by omega
        step as ⟨sz, sback, hsz1, hsz2, hsback⟩
        step as ⟨i3, hi3⟩
        have hi3w : i3.val * w.val ≤ 32 * w.val := by
          rw [hi3]; exact Nat.mul_le_mul_right _ (by omega)
        step as ⟨i4, hi4⟩
        have hprev : i4.val + k.val ≤ i.val * w.val := by
          rw [hi4, hi3]
          have : (i.val - 1 + 1) * w.val ≤ i.val * w.val := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega
        have hi4d : i4.val ≤ dn.length := by rw [hd1, hik]; omega
        step as ⟨s1, hs1v, hs1l⟩
        have hks1 : k.val ≤ s1.length := by rw [hs1l, hd1, hik]; omega
        step as ⟨s2, hs2v, hs2l⟩
        have hs2 : s2.val = rowOfStride pw.val w.val k.val (i.val - 1) := by
          have e1 : s1.val = dn.val.drop i4.val := hs1v
          rw [hs2v, List.slice_zero_j, e1, hd3, show i4.val = (i.val - 1) * w.val by rw [hi4, hi3]]
          exact prefix_row pw.val w.val k.val (i.val - 1) i1.val (by rw [hik]; rw [hi4, hi3] at hprev; exact hprev)
        have hhp := hrows (i.val - 1) (by omega)
        rw [← hs2] at hhp
        have hs2l' : s2.val.length = m.val.length := by rw [hkm]; exact hs2l
        have hxl' : x.val.length = m.val.length := by rw [hkm]; exact hxl
        have hargs : MontArgs s2.val x.val m.val n0 :=
          ⟨hs2l', hxl', by omega, by omega, hodd, hn0, hhp.1⟩
        step with hP.1 sz s2 x m n0 rfl (by rw [hsz2, hk]) hargs as ⟨s3, hs3⟩
        obtain ⟨hs3l, hs3N, hs3v⟩ := hs3
        rw [hkm] at hs3v hs3l
        have hpow : MontPow M R C i.val s3.val := ⟨hs3N, by
          have := mont_exp_mul hR hhp.2 (by simpa using hx.2) hs3v
          rwa [show i.val - 1 + 1 = i.val by omega] at this⟩
        obtain ⟨hl, hr⟩ := hnew s3 hs3l sback hsback hpow
        exact ⟨by omega, by omega, by rw [hen]; exact he, hl, hr, by omega⟩
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      exact ⟨hpl, fun j hj => hrows j (by omega)⟩
  · exact ⟨hs, hse, he, hpl, hrows⟩

end table

/-- Only the fused path needs the assembly rule. Keeping it as a premise lets
Karatsuba-only callers avoid any dependency on the power5 binding. -/
def Power5Runs (adx : Option low.x86_64.cpu.HaveBmi2Adx) (k : Nat) : Prop :=
  k % 8 = 0 → (adx = none ∨ k ≠ 16 ∧ k ≠ 32) →
  ∀ (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row) (m : Slice U64) (n0 i : U64),
    m.length = k → z.length = m.length → table.length = m.length →
    8 ≤ m.length → m.length % 8 = 0 → m.length < 2 ^ 27 →
    (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0 →
    low.x86_64.mont_exp.power5 z table m n0 i adx ⦃ r => r.length = m.length ∧
      wordsNat r.val * (2 ^ (64 * m.length)) ^ 32 % wordsNat m.val =
        wordsNat z.val ^ 32 * wordsNat (column table.val (i.val % 32)) % wordsNat m.val ⦄

theorem power5_runs {adx : Option low.x86_64.cpu.HaveBmi2Adx} {k : Nat}
    (hbmi1 : ∃ t, low.x86_64.cpu.HaveBmi1Bmi2Adx.check = ok t) : Power5Runs adx k :=
  fun _ _ z table m n0 i _ => power5_spec hbmi1 z table m n0 i adx

section window
variable (e m : Slice U64) (n0 : U64) (C : Nat)

/-- `mont_exp_in`'s pairs of squarings: each ends in the buffer it began in, and
after `s` of the two the value is `C^(t·4^s)`. -/
theorem mont_exp_in_loop2_loop0_spec (hP : MontProducts m.length) (hk2 : 2 ≤ m.length)
    (hk29 : m.length < 2 ^ 29)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0) (t : Nat)
    (iter : core.ops.range.Range Usize) (z spare : Slice U64) (hs : iter.start.val ≤ 2)
    (he : iter.end.val = 2) (hz : z.length = m.length) (hsp : spare.length = m.length)
    (hpow : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (t * 4 ^ iter.start.val) z.val) :
    low.x86_64.mont_exp.mont_exp_in_loop2_loop0 iter z m n0 spare ⦃ r =>
      r.1.length = m.length ∧ r.2.length = m.length ∧
        MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (t * 16) r.1.val ⦄ := by
  unfold low.x86_64.mont_exp.mont_exp_in_loop2_loop0
  apply loop.spec_decr_nat (fun st => 2 - st.1.start.val)
    (fun st => st.1.start.val ≤ 2 ∧ st.1.end.val = 2 ∧ st.2.1.length = m.length ∧
      st.2.2.length = m.length ∧
      MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (t * 4 ^ st.1.start.val) st.2.1.val)
  · rintro ⟨it, z, sp⟩ ⟨hs, he, hz, hsp, hpow⟩
    simp only at hs he hz hsp hpow ⊢
    unfold low.x86_64.mont_exp.mont_exp_in_loop2_loop0.body
    have hR : Nat.Coprime (2 ^ (64 * m.length)) (wordsNat m.val) := coprime_two_pow_odd hodd _
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      have hzl : z.val.length = m.val.length := hz
      have hargs : MontArgs z.val z.val m.val n0 := ⟨hzl, hzl, hk2, hk29, hodd, hn0, hpow.1⟩
      step with hP.2 sp z m n0 rfl hsp hargs as ⟨s3, hs3⟩
      obtain ⟨hs3l, hs3N, hs3v⟩ := hs3
      have hargs' : MontArgs s3.val s3.val m.val n0 := ⟨hs3l, hs3l, hk2, hk29, hodd, hn0, hs3N⟩
      step with hP.2 z s3 m n0 rfl hz hargs' as ⟨s4, hs4⟩
      obtain ⟨hs4l, hs4N, hs4v⟩ := hs4
      refine ⟨by omega, by rw [hen]; exact he, hs4l, hs3l, ⟨hs4N, ?_⟩, by omega⟩
      have := mont_exp_sqr hR (mont_exp_sqr hR hpow.2 hs3v) hs4v
      rwa [hst, pow_succ, show t * (4 ^ it.start.val * 4) = 2 * (2 * (t * 4 ^ it.start.val)) by ring]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      have h2 : it.start.val = 2 := by omega
      rw [h2] at hpow
      exact ⟨hz, hsp, hpow⟩
  · exact ⟨hs, he, hz, hsp, hpow⟩

/-- `mont_exp_in`'s windows below the top one: from `C^(e / 2^lsb)`, each
squares five times and multiplies by its window's power, gathered from the
table, until `lsb` reaches zero, leaving `C^e`. -/
theorem mont_exp_in_loop2_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (hP : MontProducts m.length) (k w : Usize) (hk : k.val = m.length) (hk2 : 2 ≤ k.val)
    (hw : k.val ≤ w.val) (hw4 : w.val < k.val + 4) (hkb : k.val < 2 ^ 29)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0)
    (powers : Slice U64) (hpl : powers.length = 32 * w.val)
    (hrows : ∀ j < 32, MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C j (rowOfStride powers.val w.val k.val j))
    (z spare term : Slice U64) (lsb : Usize) (hz : z.length = k.val) (hsp : spare.length = k.val)
    (ht : term.length = w.val) (hlsb : lsb.val % 5 = 0) (hle : lsb.val ≤ 64 * e.length)
    (hpow : MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C (wordsNat e.val / 2 ^ lsb.val) z.val) :
    low.x86_64.mont_exp.mont_exp_in_loop2 z e m n0 k powers term spare lsb ⦃ r =>
      r.1.length = k.val ∧
        MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C (wordsNat e.val) r.1.val ⦄ := by
  unfold low.x86_64.mont_exp.mont_exp_in_loop2
  apply loop.spec_decr_nat (fun st => st.2.2.2.val)
    (fun st => st.1.length = k.val ∧ st.2.1.length = w.val ∧ st.2.2.1.length = k.val ∧
      st.2.2.2.val % 5 = 0 ∧ st.2.2.2.val ≤ 64 * e.length ∧
      MontPow (wordsNat m.val) (2 ^ (64 * k.val)) C (wordsNat e.val / 2 ^ st.2.2.2.val) st.1.val)
  · rintro ⟨z, tm, sp, lsb⟩ ⟨hz, ht, hsp, hlsb, hle, hpow⟩
    simp only at hz hsp ht hlsb hle hpow ⊢
    unfold low.x86_64.mont_exp.mont_exp_in_loop2.body
    have hR : Nat.Coprime (2 ^ (64 * k.val)) (wordsNat m.val) := coprime_two_pow_odd hodd _
    have hkm : m.val.length = k.val := hk.symm
    split
    · rename_i hpos
      have hpos' : 0 < lsb.val := by simpa using hpos
      have h5 : 5 ≤ lsb.val := by omega
      step as ⟨lsb1, hlsb1⟩
      have hpow' : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C
          (wordsNat e.val / 2 ^ lsb.val * 4 ^ (0#usize : Usize).val) z.val := by
        rw [← hk]; simpa using hpow
      step with mont_exp_in_loop2_loop0_spec m n0 C hP (by omega) (by omega) hodd hn0 (wordsNat e.val / 2 ^ lsb.val)
        { start := 0#usize, «end» := 2#usize } z sp (by simp) (by simp) (by rw [hz, hk])
        (by rw [hsp, hk]) hpow' as ⟨z1, sp1, hz1, hsp1, hpow1⟩
      have hz1l : z1.val.length = m.val.length := hz1
      step with hP.2 sp1 z1 m n0 rfl hsp1 ⟨hz1l, hz1l, by omega, by omega, hodd, hn0, hpow1.1⟩ as ⟨sq, hsq⟩
      obtain ⟨hsql, hsqN, hsqv⟩ := hsq
      have h5v : (5#usize : Usize).val = 5 := rfl
      step with bits_spec e lsb1 5#usize (by simp) (by simp) (by rw [h5v]; omega) as ⟨b, hb⟩
      have hb32 : b.val < 32 := by rw [hb]; exact Nat.mod_lt _ (by norm_num)
      step with rind.x86_64.rsa.gather_spec havx tm powers b (by rw [ht]; exact hpl) hb32
        (by rw [hpl]; omega) as ⟨tm1, htm1⟩
      have htm1l : tm1.val.length = w.val := by
        rw [htm1, List.length_take, List.length_drop, ht]
        have : b.val * w.val ≤ 31 * w.val := Nat.mul_le_mul_right _ (by omega)
        have hpl' : powers.val.length = 32 * w.val := hpl
        omega
      step as ⟨s, hsv, hsl⟩
      have hs : s.val = rowOfStride powers.val w.val k.val b.val := by
        rw [hsv, List.slice_zero_j, htm1, ht, List.take_take, Nat.min_eq_left hw]; rfl
      have hrow := hrows b.val hb32
      rw [← hs] at hrow
      have hsl' : s.val.length = m.val.length := by rw [hkm]; exact hsl
      have hargs : MontArgs sq.val s.val m.val n0 :=
        ⟨hsql, hsl', by omega, by omega, hodd, hn0, hsqN⟩
      step with hP.1 z1 sq s m n0 rfl hz1 hargs as ⟨s3, hs3⟩
      obtain ⟨hs3l, hs3N, hs3v⟩ := hs3
      rw [hkm] at hs3v hs3l hsqv hsql
      rw [← hk] at hpow1
      have hpow2 := mont_exp_sqr hR hpow1.2 hsqv
      rw [show 2 * (wordsNat e.val / 2 ^ lsb.val * 16) = wordsNat e.val / 2 ^ lsb.val * 32 by ring] at hpow2
      have hexp : wordsNat e.val / 2 ^ lsb1.val =
          wordsNat e.val / 2 ^ lsb.val * 32 + b.val := by
        rw [hb, show lsb.val = lsb1.val + 5 by omega, pow_add, ← Nat.div_div_eq_div_mul,
          show (2 : Nat) ^ 5 = 32 by rfl]
        have := Nat.div_add_mod (wordsNat e.val / 2 ^ lsb1.val) 32
        omega
      refine ⟨hs3l, htm1l, hsql, by omega, by omega, ⟨hs3N, ?_⟩, by omega⟩
      rw [hexp]
      exact mont_exp_add hR hpow2 hrow.2 hs3v
    · rename_i h0
      have h0' : lsb.val = 0 := by simp at h0; omega
      simp only [WP.spec_ok]
      rw [h0', pow_zero, Nat.div_one] at hpow
      exact ⟨hz, hpow⟩
  · exact ⟨hz, ht, hsp, hlsb, hle, hpow⟩

/-- One fused window cancels the 32 Montgomery factors contributed by the accumulator. -/
private theorem power_window {M R C a b z y r : Nat} (hR : Nat.Coprime R M)
    (hz : z ≡ C ^ a * R [MOD M]) (hy : y ≡ C ^ b * R [MOD M])
    (hr : r * R ^ 32 ≡ z ^ 32 * y [MOD M]) :
    r ≡ C ^ (a * 32 + b) * R [MOD M] := by
  apply mont_cancel (hR.pow_left 32)
  refine hr.trans (((hz.pow 32).mul hy).trans ?_)
  rw [mul_pow, pow_add, pow_mul]
  unfold Nat.ModEq; congr 1; ring

/-- The fused windows preserve the residue, even if the result is not reduced. -/
theorem mont_exp_in_loop1_spec (adx : Option low.x86_64.cpu.HaveBmi2Adx)
    (hrun : Power5Runs adx m.length) (huse : adx = none ∨ m.length ≠ 16 ∧ m.length ≠ 32)
    (h8 : 8 ≤ m.length) (h0 : m.length % 8 = 0) (hbig : m.length < 2 ^ 27)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0)
    (table : alloc.vec.Vec low.x86_64.mont_exp.Row) (ht : table.length = m.length)
    (hcol : ∀ j < 32, MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C j (column table.val j))
    (z : Slice U64) (lsb : Usize) (hz : z.length = m.length)
    (hlsb : lsb.val % 5 = 0) (hle : lsb.val ≤ 64 * e.length)
    (hpow : wordsNat z.val ≡ C ^ (wordsNat e.val / 2 ^ lsb.val) * 2 ^ (64 * m.length) [MOD wordsNat m.val]) :
    low.x86_64.mont_exp.mont_exp_in_loop1 z e m n0 adx lsb table ⦃ r =>
      r.length = m.length ∧ wordsNat r.val ≡ C ^ wordsNat e.val * 2 ^ (64 * m.length) [MOD wordsNat m.val] ⦄ := by
  unfold low.x86_64.mont_exp.mont_exp_in_loop1
  apply loop.spec_decr_nat (fun st => st.2.val)
    (fun st => st.1.length = m.length ∧ st.2.val % 5 = 0 ∧ st.2.val ≤ 64 * e.length ∧
      wordsNat st.1.val ≡ C ^ (wordsNat e.val / 2 ^ st.2.val) * 2 ^ (64 * m.length) [MOD wordsNat m.val])
  · rintro ⟨acc,pos⟩ ⟨ha,h5,hbound,hinv⟩
    dsimp only at *
    unfold low.x86_64.mont_exp.mont_exp_in_loop1.body
    split
    · rename_i hpos
      have : 0 < pos.val := by simpa using hpos
      step as ⟨next,hn⟩
      step with bits_spec e next 5#usize (by simp) (by simp) (by change next.val + 5 ≤ 64 * e.length; omega) as ⟨b,hb⟩
      have hb32 : b.val < 32 := by rw [hb]; exact Nat.mod_lt _ (by norm_num)
      have htl : table.deref.length = m.length := by
        simp only [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
        exact ht
      step with hrun h0 huse acc table.deref m n0 b rfl ha htl h8 h0 hbig hn0 as ⟨r,hr,hval⟩
      rw [Nat.mod_eq_of_lt hb32, alloc.vec.Vec.deref, Slice.from_val] at hval
      have hexp : wordsNat e.val / 2 ^ next.val = wordsNat e.val / 2 ^ pos.val * 32 + b.val := by
        rw [hb, show pos.val = next.val + 5 by omega, pow_add, ← Nat.div_div_eq_div_mul,
          show (2 : Nat) ^ 5 = 32 by rfl]
        have := Nat.div_add_mod (wordsNat e.val / 2 ^ next.val) 32
        omega
      refine ⟨hr, by omega, by omega, ?_, by omega⟩
      rw [hexp]
      exact power_window (coprime_two_pow_odd hodd _) hinv (hcol _ hb32).2 hval
    · rename_i h0
      have hp : pos.val = 0 := by simp at h0; omega
      simp only [WP.spec_ok]
      rw [hp, pow_zero, Nat.div_one] at hinv
      exact ⟨ha, hinv⟩
  · exact ⟨hz,hlsb,hle,hpow⟩

end window

theorem next_multiple_of_4_spec (k : Usize) (h : k.val + 3 ≤ Usize.max) :
    core.num.Usize.next_multiple_of k 4#usize ⦃ w =>
      k.val ≤ w.val ∧ w.val < k.val + 4 ∧ w.val % 4 = 0 ⦄ := by
  unfold core.num.Usize.next_multiple_of
  step as ⟨r, hr⟩
  split
  · rename_i h0
    have : r.val = 0 := by rw [h0]; rfl
    simp only [WP.spec_ok]; omega
  · rename_i h0
    have : r.val ≠ 0 := fun h' => h0 (UScalar.eq_of_val_eq (by rw [h']; rfl))
    step as ⟨d,hd⟩
    step as ⟨w,hw⟩
    omega

/-- The scratch allocation fits even when rounded up by three words.
Aeneas also models 32-bit usize, so make this x86_64 bound explicit. -/
def ExpWidth (k : Nat) : Prop :=
  2 ≤ k ∧ k < 2 ^ 29 ∧ (k % 8 = 0 → k < 2 ^ 27) ∧ 34 * (k + 3) ≤ Usize.max

set_option maxHeartbeats 1200000 in
/-- Fixed-window exponentiation for any supported width and CPU tier, in 34 rows of
`w` words: the modulus's width rounded up to a multiple of four. -/
theorem mont_exp_in_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (z x one e m : Slice U64) (n0 : U64) (C : Nat) (adx : Option low.x86_64.cpu.HaveBmi2Adx)
    (hP : MontProducts m.length) (hk : ExpWidth m.length) (hpower : Power5Runs adx m.length)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0)
    (hz : z.length = m.length) (hxl : x.length = m.length) (hol : one.length = m.length)
    (hel : 64 * e.length ≤ Usize.max)
    (hx : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 1 x.val)
    (hone : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 0 one.val)
    (room : Slice U64) (rw' : Nat) (hrw : m.length ≤ rw') (hrw4 : rw' < m.length + 4) (hrw0 : rw' % 4 = 0)
    (hroom : room.length = 34 * rw') :
    low.x86_64.mont_exp.mont_exp_in z x one e m n0 adx room ⦃ r =>
      r.1.length = m.length ∧
        MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (wordsNat e.val) r.1.val ⦄ := by
  obtain ⟨hk2,hk29,hk27,hmax⟩ := hk
  have hkv : (Slice.len m).val = m.length := by simp
  have hkm : m.val.length = m.length := rfl
  unfold low.x86_64.mont_exp.mont_exp_in
  step as ⟨i4, hi4⟩
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only at ho
    have he0 : e.val = [] := by
      apply List.eq_nil_of_length_eq_zero
      have : e.len.val = e.val.length := by simp
      omega
    step as ⟨z1, hz1⟩
    subst hz1
    rw [he0]
    exact ⟨hol, hone⟩
  | some top =>
    simp only at ho
    obtain ⟨hi41, htop, -⟩ := ho
    have hel' : e.len.val = e.length := by simp
    step with next_multiple_of_4_spec m.len (by rw [hkv]; omega) as ⟨w, hw, hw4, hw0⟩
    have hk' : m.len.val = m.length := hkv
    have hsl : room.length = 34 * w.val := by omega
    step as ⟨i5, hi5⟩
    step as ⟨powers, scratch, back1, hp1, hp2, hp3, hp4, hback1⟩
    have hscl : scratch.length = 2 * w.val := by rw [hp2, hsl]; omega
    have hpl : powers.length = 32 * w.val := by rw [hp1, hi5]
    step with core.slice.Slice.split_at_mut.spec scratch w (by rw [hscl]; omega)
      as ⟨spare0, term, back2, hs1, hs2, hs3, hs4, hback2⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := m.len } spare0
      (by simp only; omega) as ⟨spare, ib0, hsp0, hspl, hib0⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := m.len } powers
      (by simp only; omega) as ⟨s1, ib1, hs1v, hs1l, hib1⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 s1 one
      (by rw [hs1l, hol]; simp) as ⟨s2, hs2'⟩
    subst s2
    step as ⟨i8, hi8⟩
    have hp1l : (ib1 one).length = 32 * w.val := by
      simp only [Slice.length, hib1, List.length_setSlice!]; exact hpl
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := w, «end» := i8 } (ib1 one) (by simp only [UScalar.le_equiv]; omega)
      (by simp only; omega) as ⟨s3, ib2, hs3v, hs3l, hib2⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 s3 x
      (by rw [hs3l, hxl]; omega) as ⟨s4, hs4'⟩
    subst s4
    have hone' : one.val.length = m.length := hol
    have hrows : ∀ j < (2#usize : Usize).val, MontPow (wordsNat m.val) (2 ^ (64 * m.len.val)) C j
        (rowOfStride (ib2 x).val w.val m.len.val j) := by
      intro j hj
      have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
      have hil : (ib1 one).val.length = 32 * w.val := hp1l
      rw [hib2, Slice.setSlice!_val, hk']
      rcases hj2 with rfl | rfl
      · simp only [rowOfStride, Nat.zero_mul, List.drop_zero]
        have hpw : one.val.length ≤ powers.val.length := by
          have : powers.val.length = 32 * w.val := hpl
          omega
        rw [take_setSlice_le _ _ _ _ (by omega) (by omega), hib1, ← hone', take_setSlice_zero _ _ hpw, hone']
        exact hone
      · have hx' : x.val.length = m.length := hxl
        simp only [rowOfStride, Nat.one_mul]
        rw [← hx', rowOf_setSlice _ _ _ (by omega), hx']
        exact hx
    have hxk : x.length = m.len.val := by rw [hk', hxl]
    have hxp : MontPow (wordsNat m.val) (2 ^ (64 * m.len.val)) C 1 x.val := by rw [hk']; exact hx
    have hpl2 : (ib2 x).length = 32 * w.val := by
      simp only [Slice.length, hib2, Slice.setSlice!_val, List.length_setSlice!]; exact hp1l
    step with mont_exp_in_loop0_spec x m n0 C m.len w hP hk' hw (by omega) (by omega) hodd hn0 hxk hxp
      { start := 2#usize, «end» := 32#usize } (ib2 x) hpl2 (by simp) (by simp) (by simp) hrows
      as ⟨powers3, hp3l, hrows3⟩
    step as ⟨i9, hi9⟩
    have hi4e : i4.val = 64 * e.length := by omega
    have htopb : top.val + 1 = i4.val := by omega
    step as ⟨lsb, hlsb⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11⟩
    have hi11v : i11.val = top.val % 5 + 1 := by omega
    have hsum : lsb.val + i11.val = 64 * e.length := by omega
    step with bits_spec e lsb i11 (by omega) (by omega) (by omega) as ⟨i12, hi12⟩
    have hE : wordsNat e.val < 2 ^ (lsb.val + i11.val) := by
      rw [hsum]; exact wordsNat_lt' e.val
    have hi12v : i12.val = wordsNat e.val / 2 ^ lsb.val := by
      rw [hi12]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]
      exact hE
    have hi12b : i12.val < 32 := by
      rw [hi12]
      calc _ < 2 ^ i11.val := Nat.mod_lt _ (by positivity)
        _ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 32 := by norm_num
    have htl : term.length = w.val := by rw [hs2, hscl]; omega
    step with rind.x86_64.rsa.gather_spec havx term powers3 i12 (by rw [htl]; exact hp3l)
      hi12b (by rw [hp3l]; omega) as ⟨term1, ht1⟩
    have ht1l : term1.length = w.val := by
      have hpl' : powers3.val.length = 32 * w.val := hp3l
      have hb : i12.val * w.val ≤ 31 * w.val := Nat.mul_le_mul_right _ (by omega)
      rw [Slice.length, ht1, htl, List.length_take, List.length_drop]; omega
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := m.len } term1
      (by simp only; omega) as ⟨s5, hs5v, hs5l⟩
    have hs5 : s5.val = rowOfStride powers3.val w.val m.len.val i12.val := by
      rw [hs5v, List.slice_zero_j, ht1, htl, List.take_take, Nat.min_eq_left hw]; rfl
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 z s5
      (by rw [hs5l, hz, hk']) as ⟨z1, hz1⟩
    subst z1
    step as ⟨b, hb⟩
    have hsl5 : s5.length = m.len.val := hs5l
    have hspl : spare.length = m.len.val := hspl
    have hlsb5 : lsb.val % 5 = 0 := by omega
    have hlsbe : lsb.val ≤ 64 * e.length := by omega
    have hpow : MontPow (wordsNat m.val) (2 ^ (64 * m.len.val)) C (wordsNat e.val / 2 ^ lsb.val) s5.val := by
      rw [hs5, ← hi12v]; exact hrows3 _ hi12b
    have hloop := mont_exp_in_loop2_spec e m n0 C havx hP m.len w hk' (by omega) hw hw4 (by omega) hodd hn0
      powers3 hp3l hrows3 s5 spare term1 lsb hsl5 hspl ht1l hlsb5 hlsbe hpow
    have separate : (do
        let (z2, term2, spare2) ← low.x86_64.mont_exp.mont_exp_in_loop2 s5 e m n0 m.len powers3 term1 spare lsb
        ok (z2, back1 (powers3, back2 (ib0 spare2, term2)))) ⦃ r => r.1.length = m.length ∧
          MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (wordsNat e.val) r.1.val ⦄ := by
      step with hloop as ⟨z2, _, _, hz2l, hz2⟩
      rw [hk'] at hz2l hz2
      exact ⟨hz2l, hz2⟩
    -- Aeneas duplicates the loops at the short-circuit branches.
    have hdup : low.x86_64.mont_exp.mont_exp_in_loop4 = low.x86_64.mont_exp.mont_exp_in_loop2 := rfl
    have hdup' : low.x86_64.mont_exp.mont_exp_in_loop3 = low.x86_64.mont_exp.mont_exp_in_loop1 := rfl
    simp only [hdup, hdup', lift, alloc.vec.Vec.deref_mut, low.generic.zeroise.zeroise, bind_ok]
    split
    · rename_i h8
      have h0 : m.length % 8 = 0 := by simpa [hb, hk'] using h8
      have fused (huse : adx = none ∨ m.length ≠ 16 ∧ m.length ≠ 32) :
          (do
            let table ← low.x86_64.mont_exp.power5_table powers3 w m.len
            let z2 ← low.x86_64.mont_exp.mont_exp_in_loop1 s5 e m n0 adx lsb table
            let spare1 ← low.x86_64.mont.mont_mul spare one z2 m n0
            let i13 ← low.x86_64.bignum_cmp_lt.bignum_cmp_lt spare1 m
            let ge ← 1#u64 - i13
            let z3 ← low.x86_64.bignum_optsub.bignum_optsub z2 spare1 m ge
            ok (z3, back1 (powers3, back2 (ib0 spare1, term1)))) ⦃ r => r.1.length = m.length ∧
              MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (wordsNat e.val) r.1.val ⦄ := by
        step with power5_table_spec powers3 w m.len hw hp3l as ⟨table,ht,hcol⟩
        have hcols : ∀ j < 32, MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C j (column table.val j) := by
          intro j hj
          rw [hcol j hj, ← hk']
          exact hrows3 j hj
        rw [hk'] at hpow ht hsl5 hspl
        step with mont_exp_in_loop1_spec e m n0 C adx hpower huse (by omega) h0 (hk27 h0)
          hodd hn0 table ht hcols s5 lsb hsl5 hlsb5 hlsbe hpow.2 as ⟨z2,hz2,hres⟩
        have args : MontArgs one.val z2.val m.val n0 := ⟨hol, hz2, hk2, hk29, hodd, hn0, hone.1⟩
        step with hP.1 spare one z2 m n0 rfl hspl args as ⟨prod,hprod⟩
        obtain ⟨hlen,hlt,hmod⟩ := hprod
        step with bignum_cmp_lt_spec prod m as ⟨lt,hlt'⟩
        rw [ite_eq_left hlt] at hlt'
        step as ⟨ge,hge⟩
        step with bignum_optsub_spec z2 prod m ge (hlen.trans hz2.symm) hz2.symm as ⟨out,ho,hval⟩
        rw [ite_eq_left (show ge.val = 0 by omega)] at hval
        refine ⟨ho.trans hz2, ?_⟩
        rw [hkm] at hmod
        unfold MontPow
        rw [hval]
        exact ⟨hlt, mont_exp_add (coprime_two_pow_odd hodd _) hone.2 hres hmod |>.trans
          (by rw [zero_add])⟩
      split
      · exact fused (Or.inl (by simpa using ‹adx.isNone = true›))
      · split
        · simp only [bind_ok, ↓reduceIte]
          exact separate
        · simp only [bind_ok, ↓reduceIte]
          exact separate
        · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          rename_i h16 h32
          exact fused (Or.inr (by rw [← hk']; exact ⟨h16,h32⟩))
    · exact separate

/-- `mont_exp_by` gives `mont_exp_in` its rows on the stack for up to 32 words, and
on the heap above. -/
theorem mont_exp_by_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (z x one e m : Slice U64) (n0 : U64) (C : Nat) (adx : Option low.x86_64.cpu.HaveBmi2Adx)
    (hP : MontProducts m.length) (hk : ExpWidth m.length) (hpower : Power5Runs adx m.length)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0)
    (hz : z.length = m.length) (hxl : x.length = m.length) (hol : one.length = m.length)
    (hel : 64 * e.length ≤ Usize.max)
    (hx : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 1 x.val)
    (hone : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 0 one.val) :
    low.x86_64.mont_exp.mont_exp_by z x one e m n0 adx ⦃ r =>
      r.length = m.length ∧
        MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (wordsNat e.val) r.val ⦄ := by
  have hkv : (Slice.len m).val = m.length := by simp
  obtain ⟨hk2, hk29, hk27, hmax⟩ := id hk
  unfold low.x86_64.mont_exp.mont_exp_by low.x86_64.mont_exp.STACK_WORDS
  step
  step
  step
  step
  step with next_multiple_of_4_spec m.len (by rw [hkv]; omega) as ⟨w, hw, hw4, hw0⟩
  rw [hkv] at hw hw4
  split
  · rename_i h32
    have h32' : m.length ≤ 32 := by rw [← hkv]; exact h32
    step as ⟨i3, hi3⟩
    step as ⟨s, back, hs, hsl, hb⟩
    step with mont_exp_in_spec havx z x one e m n0 C adx hP hk hpower hodd hn0 hz hxl hol hel hx hone
      s w.val hw hw4 hw0 (by rw [hsl, hi3]) as ⟨z1, room, hz1, hp⟩
    exact ⟨hz1, hp⟩
  · step as ⟨i3, hi3⟩
    step with alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 i3 rfl as ⟨heap, _, hheapl⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
    have hsl : heap.slice.length = i3.val := hheapl
    step with mont_exp_in_spec havx z x one e m n0 C adx hP hk hpower hodd hn0 hz hxl hol hel hx hone
      heap.slice w.val hw hw4 hw0 (by rw [hsl, hi3]) as ⟨z1, room, hz1, hp⟩
    simp only [low.generic.zeroise.zeroise, bind_ok, WP.spec_ok]
    exact ⟨hz1, hp⟩

theorem mont_exp_spec (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (z x one e m : Slice U64) (n0 : U64) (C : Nat) (adx : Option low.x86_64.cpu.HaveBmi2Adx)
    (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (hP : MontProducts m.length) (hk : ExpWidth m.length) (hpower : Power5Runs adx m.length)
    (hodd : wordsNat m.val % 2 = 1) (hn0 : (wordsNat m.val * n0.val + 1) % 2 ^ 64 = 0)
    (hz : z.length = m.length) (hxl : x.length = m.length) (hol : one.length = m.length)
    (hel : 64 * e.length ≤ Usize.max)
    (hx : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 1 x.val)
    (hone : MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C 0 one.val) :
    low.x86_64.mont_exp.mont_exp z x one e m n0 ⦃ r =>
      r.length = m.length ∧
        MontPow (wordsNat m.val) (2 ^ (64 * m.length)) C (wordsNat e.val) r.val ⦄ := by
  unfold low.x86_64.mont_exp.mont_exp
  simp only [hadx, bind_ok]
  exact mont_exp_by_spec havx z x one e m n0 C adx hP hk hpower hodd hn0 hz hxl hol hel hx hone

/-- `PosInt::mont_exp` at any supported width returns a representative of
`C^e` in the Montgomery domain, where `self` stands for `C` and `one_mont` for
`C^0`, at `n`'s width. -/
theorem posint_mont_exp_spec {N : Usize} (havx : ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t)
    (adx : Option low.x86_64.cpu.HaveBmi2Adx) (hadx : low.x86_64.cpu.HaveBmi2Adx.check = ok adx)
    (self one_mont e n : low.posint.PosInt N) (n0 : U64) (C : Nat)
    (hP : MontProducts n.used.val) (hk : ExpWidth n.used.val)
    (hpower : Power5Runs adx n.used.val) (hN : n.used.val ≤ N.val)
    (he : e.used.val ≤ N.val) (hel : 64 * e.used.val ≤ Usize.max)
    (hodd : wordsNat (lowWords n n.used) % 2 = 1)
    (hn0 : (wordsNat (lowWords n n.used) * n0.val + 1) % 2 ^ 64 = 0)
    (hx : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 1 (lowWords self n.used))
    (hone : MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C 0
      (lowWords one_mont n.used)) :
    low.posint.PosInt.mont_exp self one_mont e n n0 ⦃ r => r.used = n.used ∧
      MontPow (wordsNat (lowWords n n.used)) (2 ^ (64 * n.used.val)) C (wordsNat (lowWords e e.used))
        (lowWords r n.used) ⦄ := by
  unfold low.posint.PosInt.mont_exp low.posint.PosInt.as_mut_words
    low.posint.PosInt.as_words_with_len_of low.posint.PosInt.as_words low.posint.PosInt.zero
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1v, hs1l⟩
  step as ⟨s2, hs2v, hs2l⟩
  step as ⟨s3, hs3v, hs3l⟩
  step as ⟨s4, hs4v, hs4l⟩
  have hk4 : s4.length = n.used.val := hs4l
  have hs4 : s4.val = lowWords n n.used := by simp [hs4v, lowWords]
  have hs1 : s1.val = lowWords self n.used := by simp [hs1v, lowWords]
  have hs2 : s2.val = lowWords one_mont n.used := by simp [hs2v, lowWords]
  have hs3 : s3.val = lowWords e e.used := by simp [hs3v, lowWords]
  rw [← hs4] at hx hone hodd hn0 ⊢
  rw [← hs1] at hx
  rw [← hs2] at hone
  rw [← hk4] at hx hone ⊢
  rw [← hk4] at hP hk hpower
  step with mont_exp_spec havx s s1 s2 s3 s4 n0 C adx hadx hP hk hpower hodd hn0 (by rw [x_post1, hk4])
    (by rw [hs1l, hk4]) (by rw [hs2l, hk4]) (by rw [hs3l]; exact hel) hx hone as ⟨s5, hs5l, hs5⟩
  obtain ⟨h1, -⟩ := mont_into_post ({ n with words := Array.repeat N 0#u64 } : low.posint.PosInt N) n back
    x_post2 hN s5 (by rw [hs5l, hk4])
  have h1' : lowWords ({ words := back s5, used := n.used } : low.posint.PosInt N) s4.length = s5.val := by
    rw [hk4]; exact h1
  rw [h1', ← hs3]
  exact hs5

end rind.x86_64
