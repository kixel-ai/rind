module
public import Rind.Armv7.Nist.Comb
public import Rind.Armv7.Nist.Row
public import Rind.P256Table
public import Rind.P256Booth
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The six-bit generator walk, including windows straddling a word,
masked row selection and skipping the mixed sum for a zero digit. -/

namespace rind.armv7.nist
open low.generic.limb32 comb rind.spec.booth256

abbrev Table := Std.Array Row 43#usize
abbrev Rows := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Row)

private theorem mask6 (a : BitVec 64) :
    (a &&& 63#64).toNat = (a &&& 255#64).toNat % 64 := by
  simp only [BitVec.toNat_and, show (255#64).toNat = 2 ^ 8 - 1 by rfl,
    show (63#64).toNat = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem low6 (A B s : Nat) (hs : s ≤ 58) :
    (A + 2 ^ 64 * B) / 2 ^ s % 64 = A / 2 ^ s % 64 := by
  have hd : 2 ^ s * 64 ∣ 2 ^ 64 := by
    rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self A, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd B), add_zero, Nat.mod_mod]

private theorem recode (v s : U8) (hv : v.val ≤ 64)
    (hs : s.bv = (core.num.U8.wrapping_sub 32#u8 v).bv >>> (7 : Nat)) :
    p256.select_u8 s v (core.num.U8.wrapping_sub 64#u8 v) ⦃ d => Digit v.val d.val s.val ⦄ := by
  have h : ∀ w : BitVec 8, w.toNat ≤ 64 →
      let b := (32 - w) >>> (7 : Nat)
      let r := ((64 - w) &&& -b) ||| (w &&& ~~~(-b))
      b.toNat = (if w.toNat ≤ 32 then 0 else 1) ∧ r.toNat = (if w.toNat ≤ 32 then w.toNat else 64 - w.toNat) := by
    decide +kernel
  unfold p256.select_u8
  simp only [core.num.U8.wrapping_neg, lift, bind_ok, WP.spec_ok]
  have he := h v.bv hv
  constructor <;> simp only [UScalar.val, UScalar.bv_or, UScalar.bv_and, UScalar.bv_not,
    hs, core.num.U8.wrapping_sub_bv_eq]
  · exact he.1
  · exact he.2

private theorem chosen (t : Table) (ht : p256Tabulates p256G t) (i : Nat) (hi : i < 43)
    (d : U8) (hd : d.val ≤ 32) (z : AffineWords) :
    p256.row_select z t.val[i]! d ⦃ r =>
      p256Represents2 (if d.val = 0 then some (0, 0) else p256Pow p256G (64 ^ i * d.val)) (pairNat r.val) ⦄ := by
  apply WP.spec_mono (row_select_spec z _ d hd)
  intro r hr
  rw [hr]
  split
  · simp [p256Represents2, p256_pos]
  · simpa only [Nat.pow_mul, show 2 ^ 6 = 64 by decide] using ht i hi d.val (by omega) hd

private theorem signed_entry {u v : F} {x : Limbs} {d s : U8} {i : Nat}
    (he : some (u.val, v.val) = if d.val = 0 then some (0, 0) else p256Pow p256G (64 ^ i * d.val))
    {y y' : Limbs} (hy : Encoded y v) (hy' : Encoded y' (-v)) (hx : x = if s.val = 0 then y else y') :
    ∃ w : F, Encoded x w ∧ (d.val ≠ 0 → some (u.val, w.val) = p256ZPow p256G (term i d.val s.val)) := by
  rw [hx, term]
  split
  · exact ⟨v, hy, fun h => by simpa only [ite_eq_right h, P256Laws.zpow_natCast] using he⟩
  · refine ⟨-v, hy', fun h => ?_⟩
    rw [ite_eq_right h] at he
    rw [← p256Laws.neg_zpow _ p256OnCurve_G, P256Laws.zpow_natCast, ← he]
    simp only [p256Neg, rind.spec.nist.neg, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ p256_prime.pos), rind.spec.nist.natCast_neg_mod, ZMod.natCast_zmod_val]

private theorem combine {p : Triple} {b : XYZ} {u v : F} {k i c : Nat} {a : Int} {s d : U8}
    (hk : k < n256) (hi : i < 43) (h : Prefix k i c a) (hd : Digit (chunk k i + c) d.val s.val)
    (ha : b.point = p256ZPow p256G a) (he : d.val ≠ 0 → some (u.val, v.val) = p256ZPow p256G (term i d.val s.val))
    (hp : Holds p (b.mix u v)) (hz : d.val ≠ 0) :
    Represents p (p256ZPow p256G (a + term i d.val s.val)) := by
  have hn := distinct h hk hi hd hz
  rw [← ha, ← he hz] at hn
  exact ⟨_, hp, by rw [XYZ.mix_point _ _ _ hn, ha, he hz, p256Laws.mul_zpow _ p256OnCurve_G]⟩

set_option maxHeartbeats 1800000 in
theorem generator_loop (t : Table) (ht : p256Tabulates p256G t) (it : Rows) (k : Words)
    (hk : wordsNat k.val < n256) (ht' : it.iter.slice.val = t.val) (hi : it.iter.i = it.count.val)
    (hz : it.count.val = 0) :
    p256.p256_scalarmulbase_loop it k origin 0#u8 ⦃ r => Represents r (p256Pow p256G (wordsNat k.val)) ⦄ := by
  unfold p256.p256_scalarmulbase_loop
  apply loop.spec_decr_nat (fun q => 43 - q.1.count.val)
    (fun q => q.1.iter.slice.val = t.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val ≤ 43 ∧
      ∃ a, Prefix (wordsNat k.val) q.1.count.val q.2.2.val a ∧ Represents q.2.1 (p256ZPow p256G a))
  · rintro ⟨it, p, c⟩ ⟨ht', hi, hu, a, h, b, hb, he⟩
    simp only at ht' hi hu h hb he ⊢
    unfold p256.p256_scalarmulbase_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 43 := by simp [Slice.len, ht']
    split
    · rename_i hlt
      have hi' : it.count.val < 43 := by omega
      have hr : it.iter.slice[it.iter.i] = t.val[it.count.val]! := by
        show it.iter.slice.val[it.iter.i]'(by simp [Slice.len] at hlt; omega) = _
        rw [← getElem!_pos, ht', hi]
      rw [hr]
      step as ⟨i, hi1⟩
      step as ⟨bit, hbit⟩
      step as ⟨word, hw⟩
      step as ⟨shift, hs⟩
      step as ⟨x, hx⟩
      step as ⟨v, _, hv⟩
      have hwd : word.val < 4 := by omega
      have hbits := window_bits (wordsNat k.val) bit.val _ _
        (by rw [← hw]; exact wordsNat_chunk k.val k.property word.val hwd)
      have hchunk : chunk (wordsNat k.val) it.count.val = (x.val + 2 ^ 64 *
          (if word.val + 1 < 4 then k.val[word.val + 1]!.val else 0)) / 2 ^ shift.val % 64 := by
        rw [← getElem!_pos] at hx
        rw [← hx, ← hs] at hbits
        rw [chunk, show 64 ^ it.count.val = 2 ^ bit.val by rw [hbit, Nat.pow_mul]]
        omega
      apply WP.spec_bind (Pₘ := fun q : Rows × U64 =>
        q.1.iter.slice.val = t.val ∧ q.1.iter.i = q.1.count.val ∧ q.1.count.val = it.count.val + 1 ∧
        (q.2 &&& 63#u64).val = chunk (wordsNat k.val) it.count.val)
      · rw [hchunk]
        split
        · rename_i h58
          have h58' : 58 < shift.val := by scalar_tac
          split
          · rename_i h3
            have h3' : word.val < 3 := by scalar_tac
            step as ⟨j, hj⟩
            step as ⟨y, hy⟩
            step as ⟨l, hl, _⟩
            step as ⟨z, _, hz'⟩
            refine ⟨ht', by omega, hi1, ?_⟩
            rw [← getElem!_pos] at hy
            rw [hj] at hy
            simp only [show word.val + 1 < 4 by omega, ↓reduceIte, ← hy]
            show ((v ||| z) &&& 63#u64).bv.toNat = _
            rw [UScalar.bv_and, UScalar.bv_or, hv, hz', hl, show (63#u64).bv = 63#64 by rfl,
              mask6, bv_window_hi _ _ _ (by omega), UScalar.bv_toNat, UScalar.bv_toNat]
            omega
          · rename_i h3
            have h3' : word.val = 3 := by scalar_tac
            simp only [bind_ok, WP.spec_ok]
            refine ⟨ht', by omega, hi1, ?_⟩
            simp only [show ¬ (word.val + 1 < 4) by omega, ↓reduceIte, mul_zero, add_zero]
            rw [UScalar.val_and, show (63#u64).val = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
              ← UScalar.bv_toNat v, hv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            rfl
        · rename_i h58
          have h58' : shift.val ≤ 58 := by scalar_tac
          simp only [WP.spec_ok]
          refine ⟨ht', by omega, hi1, ?_⟩
          rw [low6 _ _ _ h58', UScalar.val_and, show (63#u64).val = 2 ^ 6 - 1 by rfl,
            Nat.and_two_pow_sub_one_eq_mod, ← UScalar.bv_toNat v, hv, BitVec.toNat_ushiftRight,
            Nat.shiftRight_eq_div_pow]
          rfl
      · rintro ⟨it', w⟩ ⟨ht1, hi2, hi3, hw'⟩
        simp only at ht1 hi2 hi3 hw' ⊢
        simp only [lift, bind_ok]
        step as ⟨s, _, hs'⟩
        rw [opaque_u8, bind_ok]
        let bf := core.num.U8.wrapping_add (UScalar.cast .U8 (w &&& 63#u64)) c
        have hc := h.carry
        have hv' : bf.val = chunk (wordsNat k.val) it.count.val + c.val := by
          unfold bf
          simp only [core.num.U8.wrapping_add_val_eq, UScalar.cast_val_eq, hw', UScalar.size, UScalarTy.numBits]
          unfold chunk
          omega
        step with recode bf s (by rw [hv']; unfold chunk; omega) hs' as ⟨d, hd⟩
        rw [hv'] at hd
        step with chosen t ht _ hi' d hd.bounds.1 _ as ⟨e, he'⟩
        step with affine_spec e he' as ⟨q, u, v, hu', hv', he''⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        rw [← getElem!_pos] at hx hy
        rw [← hx] at hu'
        rw [← hy] at hv'
        step with fe_opp hv' as ⟨y', hy'⟩
        step with select_spec s y y' hd.bounds.2 as ⟨z, hz'⟩
        obtain ⟨v', hv'', hvpt⟩ := signed_entry he'' hv' hy' hz'
        step with jmixadd_spec (q := Array.make 2#usize [x,z] (by simp)) (u := u) (v := v') hb (by exact hu') (by exact hv'') as ⟨r, hr'⟩
        step with nonzero_u8_spec d as ⟨nz, hnz⟩
        step with select_point_spec nz p r (by rw [hnz]; split <;> decide) as ⟨out, hout⟩
        refine ⟨ht1, hi2, by omega, ⟨_, hi3.symm ▸ h.next hd, ?_⟩, by omega⟩
        rw [hout, hnz]
        by_cases h0 : d.val = 0
        · simp [h0, term]
          exact ⟨_, hb, he⟩
        · simp only [h0, ↓reduceIte, one_ne_zero]
          exact combine hk hi' h hd he hvpt hr' h0
    · have hh : it.count.val = 43 := by omega
      rw [hh] at h
      rw [finish h hk] at he
      have hp : Represents p (p256Pow p256G (wordsNat k.val)) := ⟨_, hb, he⟩
      simpa [WP.spec_ok] using hp
  · simp only
    exact ⟨ht', hi, by omega, 0, by rw [hz]; exact start _, origin_spec⟩

end rind.armv7.nist
