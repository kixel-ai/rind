module
public import Rind.Armv7.Nist.P521.Windows
public import Rind.Armv7.Nist.P521.Fold
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The two subtractions choose a scalar in the lower half and the sign
of the input point. The sign and the choice at infinity are made by
selection after evaluating both candidates. -/

namespace rind.armv7.nist.P521
open low.generic.limb32 rind.spec.comb521
open rind.spec.nist (fromM)
set_option exponentiation.threshold 768

private theorem half_N : wordsNat p521.HALF_N.val = n521 / 2 := by unfold p521.HALF_N; rfl

set_option maxHeartbeats 1200000 in
theorem p521_jscalarmul_spec (z : PointWords) (scalar : Words) (x : PointWords) {P : rind.spec.nist.Point}
    (hP : p521OnCurve P) (hx : p521Represents P x.val) :
    p521.p521_jscalarmul z scalar x ⦃ r => p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ := by
  obtain ⟨X, rfl⟩ := p521_exists_fromM P hP
  unfold p521.p521_jscalarmul
  step with bignum_mod_n521_spec _ scalar as ⟨k, hk⟩
  step with coords_spec x as ⟨p, ha⟩
  step as ⟨v, hv⟩
  have ez := ha.z
  rw [← getElem!_pos] at hv
  rw [← hv] at ez
  step with nonzero_spec ez as ⟨f, hf⟩
  simp only [lift, bind_ok]
  step with split_spec p521.N as ⟨n, hn⟩
  step with split_spec k as ⟨u, hu⟩
  step with sub_spec n u as ⟨d, _, _, hd⟩
  step with split_spec p521.HALF_N as ⟨h, hh⟩
  step with sub_spec h u as ⟨l, b, hb, hl⟩
  rw [hn, wordsNat_N, hu, hk] at hd
  rw [hh, half_N, hu, hk] at hl
  have hm := Nat.mod_lt (wordsNat scalar.val) n521_prime.pos
  have ed : eval521 d = n521 - wordsNat scalar.val % n521 := by
    have := eval521_lt d
    unfold n521 at hd hm ⊢
    omega
  have ec : (UScalar.cast .U8 b).val = b.val := by
    rw [UScalar.cast_val_eq, UScalarTy.numBits, Nat.mod_eq_of_lt (by omega)]
  have eb : b.val = 0 ↔ ¬ n521 / 2 < wordsNat scalar.val % n521 := by
    have := eval521_lt l
    unfold n521 at hl hm ⊢
    omega
  simp only [opaque_u8, bind_ok]
  step with select_words_spec _ u d (by rwa [ec]) as ⟨r, hr⟩
  step with join_spec r as ⟨m, em⟩
  step as ⟨y, hy⟩
  have ey := ha.y
  rw [← getElem!_pos] at hy
  rw [← hy] at ey
  step with fe_opp ey as ⟨z', ez'⟩
  step with select_spec (UScalar.cast .U8 b) y z' (by rwa [ec]) as ⟨s, hs⟩
  step as ⟨q, eq⟩
  have hq : Represents q (fromM (if (UScalar.cast .U8 b).val = 0 then X else -X)) := by
    rw [eq, hs]
    split
    · have heq : p.set 1#usize y = p := by
        apply Std.Array.ext
        rw [Std.Array.set_val_eq, hy, show (1#usize).val = 1 by rfl, List.set_getElem!]
      rw [heq]
      exact ⟨_, ha, decoded_point hx⟩
    · rw [← rind.spec.nist.neg_fromM]
      exact ha.neg (decoded_point hx) ez'
  simp only [hr, ec, eb, ite_not, apply_ite eval521, hu, hk, ed] at em
  simp only [ec, eb, ite_not] at hq
  obtain ⟨hbnd, heq⟩ := reflect X (wordsNat scalar.val)
  rw [← em] at hbnd heq
  simp only [bind_ok, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  have ht : (Array.repeat 16#usize q).to_slice.len = 16#usize := by scalar_tac
  rw [ht]
  step with multiples_spec hq as ⟨t, t_ok⟩
  simp only [bind_ok, core.slice.Slice.iter]
  step as ⟨it, hi, hj⟩
  step with padded_spec it m (by simp [hi]) (by simp [hi, hj]) (by simp [hj]) as ⟨bytes, hbytes⟩
  step with booth_w5_spec bytes 104#usize (by simp) as ⟨digit, _, h_d, _⟩
  rw [hbytes] at h_d
  step with lookup_spec t_ok digit 0#u8 (h_d ▸ (bounds _ _).1) (by simp) as ⟨ini, hinit⟩
  simp only [signed, ite_true, h_d, top _ hbnd] at hinit
  step with windows_spec t bytes _ t_ok hbnd hbytes hinit as ⟨acc, hacc⟩
  rw [heq] at hacc
  have hflag : (core.num.U8.wrapping_sub 1#u8 f).val =
      if (decoded x).z = 0 then 1 else 0 := by
    rw [core.num.U8.wrapping_sub_val_eq, hf]; split <;> simp [U8.size, U8.numBits]
  step with select_point_spec _ acc origin (by rw [hflag]; split <;> decide) as ⟨out, hout⟩
  have hout' : Represents out (p521Pow (fromM X) (wordsNat scalar.val)) := by
    rw [hout, hflag]
    by_cases hz : (decoded x).z = 0
    · have h0 : fromM X = none := by rw [← decoded_point hx]; simp [rind.spec.nist.Jacobian.point, hz]
      rw [p521Pow, rind.spec.nist.pow_fromM, rind.spec.nist.eq_zero_of_fromM h0, nsmul_zero]
      simpa [hz, fromM] using origin_spec
    · simpa [hz] using hacc
  obtain ⟨a, ha', ea⟩ := hout'
  rw [← ea]
  exact point_spec ha'

end rind.armv7.nist.P521
