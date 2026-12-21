module
public import Rind.Armv7.Nist.Windows
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The variable-base multiplier on a finite curve point. Reducing a
scalar and, above half the order, negating both the scalar and the
point leave the result unchanged. -/

namespace rind.armv7.nist
open low.generic.limb32 rind.spec.comb384

private theorem half_N : wordsNat p256.HALF_N.val = n256 / 2 := by unfold p256.HALF_N; rfl

private theorem normalize_scalar (P : P256Point) (hP : p256OnCurve P) (hf : P ≠ none)
    (k : Nat) (b : U8) (m : Nat)
    (hm : m = if b.val = 0 then k % n256 else n256 - k % n256) :
    p256Pow (if b.val = 0 then P else p256Neg P) m = p256Pow P k := by
  obtain ⟨X, hX⟩ := exists_fromM P hP
  have hx : X ≠ 0 := by intro h; subst X; exact hf hX.symm
  obtain ⟨G, _, hg, hn⟩ := fromM_G
  have ho : addOrderOf X = n256 :=
    rind.spec.nist.addOrderOf_eq p256_noRoot (by unfold p256 n256; decide) hg hn hx
  have he : (k % n256) • X = k • X := ho ▸ mod_addOrderOf_nsmul X k
  rw [← hX, hm, p256Pow, p256Neg, rind.spec.nist.neg_fromM]
  split
  · rw [rind.spec.nist.pow_fromM, rind.spec.nist.pow_fromM, he]
  · rw [rind.spec.nist.pow_fromM, rind.spec.nist.pow_fromM, ← natCast_zsmul (-X), zsmul_neg,
      natCast_zsmul, sub_nsmul _ (Nat.mod_lt k prime_n256.pos).le, ← ho, addOrderOf_nsmul_eq_zero,
      zero_add, neg_neg, ho, he]

private theorem top (k : Nat) (hk : k ≤ n256 / 2) :
    boothD (window k 51) = prefixK k 51 := by
  unfold boothD window prefixK borrow
  norm_num
  unfold n256 at hk
  split <;> omega

set_option maxHeartbeats 1000000 in
theorem p256_montjscalarmul_spec (z : PointWords) (scalar : Words) (x : PointWords) {P : P256Point}
    (hP : p256OnCurve P) (hf : P ≠ none) (hx : p256Represents P (tripleNat x.val)) :
    p256.p256_montjscalarmul z scalar x ⦃ r => p256Represents (p256Pow P (wordsNat scalar.val)) (tripleNat r.val) ⦄ := by
  unfold p256.p256_montjscalarmul
  step as ⟨k, hk⟩
  step with coords_spec x hx as ⟨p, a, ha, he⟩
  step as ⟨n, hn⟩
  step as ⟨u, hu⟩
  step as ⟨d, f, hf1, hd⟩
  step as ⟨h, hh⟩
  step as ⟨l, b, hb, hl⟩
  rw [wordsNat_N] at hn
  rw [half_N] at hh
  rw [hk] at hu
  rw [hn, hu] at hd
  rw [hh, hu] at hl
  rw [opaque_u8, bind_ok]
  step with select_words_spec b u d hb as ⟨v, hv⟩
  step as ⟨m, hm⟩
  have hmod := Nat.mod_lt (wordsNat scalar.val) prime_n256.pos
  have hm' : wordsNat m.val = if b.val = 0 then wordsNat scalar.val % n256 else n256 - wordsNat scalar.val % n256 := by
    rw [hm, hv]
    have := eval256_lt d
    split
    · exact hu
    · unfold n256 at hd hmod ⊢; omega
  have half : wordsNat m.val ≤ n256 / 2 := by
    have := eval256_lt l
    rw [hm']
    unfold n256 at hl hmod ⊢
    split <;> omega
  step as ⟨y, hy⟩
  have ey := ha.y
  rw [← getElem!_pos] at hy
  rw [← hy] at ey
  step with fe_opp ey as ⟨y', ey'⟩
  step with select_spec b y y' hb as ⟨s, hs⟩
  step as ⟨q, hq⟩
  let Q := if b.val = 0 then P else p256Neg P
  have hr : Represents q Q := by
    rw [hq, hs]
    unfold Q
    split
    · have heq : p.set 1#usize y = p := by
        apply Std.Array.ext
        rw [Std.Array.set_val_eq, hy, show (1#usize).val = 1 by rfl, List.set_getElem!]
      rw [heq]
      exact ⟨_, ha, he⟩
    · exact ha.neg he ey'
  have hQ : p256OnCurve Q := by unfold Q; split; exact hP; exact p256Neg_onCurve _ hP
  have ho := p256_order Q hQ (by unfold Q; split; exact hf; cases P <;> simp [p256Neg, rind.spec.nist.neg] at hf ⊢)
  simp only [lift, bind_ok]
  have ht : (Array.repeat 16#usize q).to_slice.len = 16#usize := by scalar_tac
  rw [ht]
  step with multiples_spec hr hQ ho as ⟨t, t_ok⟩
  simp only [bind_ok, core.slice.Slice.iter]
  step as ⟨it, hi, hj⟩
  step with padded_spec it m (by simp [hi]) (by simp [hi, hj]) (by simp [hj]) as ⟨bytes, hbytes⟩
  step with booth_w5_spec bytes 51#usize (by simp) as ⟨digit, _, h_d, _⟩
  rw [hbytes] at h_d
  step with lookup_spec hQ t_ok digit 0#u8 (h_d ▸ (bounds _ _).1) (by simp) as ⟨acc, hacc⟩
  simp only [signed, ite_true, h_d, top _ half] at hacc
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  step with windows_spec t bytes _ hQ ho t_ok half hbytes hacc as ⟨r, hr'⟩
  step with point_spec r as ⟨out, hout⟩
  obtain ⟨c, hc, hc'⟩ := hr'
  rw [hout, ← normalize_scalar P hP hf _ b _ hm', ← hc']
  exact hc.represents

end rind.armv7.nist
