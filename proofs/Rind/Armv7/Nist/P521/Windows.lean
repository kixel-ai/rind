module
public import Rind.Armv7.Nist.P521.Zero
public import Rind.Armv7.Nist.Ranges
public import Rind.Armv7.Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The variable-base table contains 1 through 16 times the input.
The signed prefix accumulated above a window includes the borrow from
that window. Five doublings separate the prefix from the next digit. -/

namespace rind.armv7.nist.P521
open low.generic.limb32 rind.spec.comb521

variable {p : Triple} {X : p521Curve.Point}
set_option exponentiation.threshold 768

private theorem table_add {a b : Int} {q : Triple} (hp : Represents p (multiple X a))
    (hq : Represents q (multiple X b)) (ha : |a| ≤ 16) (hb : |b| ≤ 16)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hne : a ≠ b) :
    p521.jadd p q ⦃ r => Represents r (multiple X (a + b)) ⦄ := by
  by_cases hX : X = 0
  · subst X
    simp only [multiple, zsmul_zero] at hp hq ⊢
    obtain ⟨u, hu, he⟩ := hp
    obtain ⟨v, hv, -⟩ := hq
    have hz : u.z = 0 := by
      change u.point = none at he
      simpa [rind.spec.nist.Jacobian.point] using he
    exact WP.spec_mono (jadd_spec hu hv) fun _ hr =>
      ⟨_, hr, by simp [XYZ.add, sum, rind.spec.nist.Jacobian.point, hz, rind.spec.nist.fromM]⟩
  rw [← multiple_add]
  exact hp.add hq (small_finite hX ha ha0) (small_finite hX hb hb0) (small_ne hX ha hb hne)

theorem multiples_spec (hp : Represents p (rind.spec.nist.fromM X)) :
    p521.p521_jscalarmul_loop0 ⟨1#usize, 16#usize⟩ (Array.repeat 16#usize p)
      ⦃ t => Tabulates t X 16 ⦄ := by
  unfold p521.p521_jscalarmul_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 16 ∧ Tabulates q.2 X q.1.start.val)
  · rintro ⟨it, t⟩ ⟨he, hl, hu, ht⟩
    simp only at he hl hu ht ⊢
    unfold p521.p521_jscalarmul_loop0.body
    step as ⟨o, it', ho', he'⟩
    split_ifs at ho' with hlt
    · obtain ⟨rfl, hst⟩ := ho'
      simp only
      step as ⟨m, hm⟩
      apply WP.spec_bind (Pₘ := fun v => Represents v (multiple X (it.start.val + 1 : Nat)))
      · split
        · rename_i hodd
          step as ⟨j, hj⟩
          step as ⟨u, hu'⟩
          have h := ht j.val (by omega)
          rw [← getElem!_pos] at hu'
          rw [← hu'] at h
          apply WP.spec_mono h.double
          intro r hr
          rw [multiple_add X, show ((j.val + 1 : Nat) : Int) + (j.val + 1 : Nat) =
            (it.start.val + 1 : Nat) by omega] at hr
          exact hr
        · rename_i heven
          step as ⟨j, hj⟩
          step as ⟨u, hu'⟩
          step as ⟨v, hv⟩
          have h := ht j.val (by omega)
          have h0 := ht 0 (by omega)
          rw [← getElem!_pos] at hu' hv
          rw [← hu'] at h
          rw [← hv] at h0
          have hm' : m.val ≠ 1 := heven
          have hjpos : 0 < j.val := by omega
          apply WP.spec_mono (table_add h h0 (by rw [abs_le]; omega) (by decide)
            (by omega) (by decide) (by omega))
          intro r hr
          rw [show ((j.val + 1 : Nat) : Int) + (0 + 1 : Nat) =
            (it.start.val + 1 : Nat) by omega] at hr
          exact hr
      · intro v hv
        step as ⟨r, hr⟩
        refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
        intro k hk
        rw [hr, Std.Array.set_val_eq, getElem!_pos _ k (by simp; omega), List.getElem_set]
        split
        · subst k; exact hv
        · rw [← getElem!_pos]; exact ht k (by omega)
    · obtain ⟨rfl, -⟩ := ho'
      rw [show it.start.val = 16 by omega] at ht
      exact (WP.spec_ok _).mpr ht
  · refine ⟨rfl, by simp, by simp, ?_⟩
    intro k hk
    change k < 1 at hk
    rw [show k = 0 by omega, zero_add, Nat.cast_one, multiple, one_zsmul]
    exact hp

private theorem times32 {n : Int} (hp : Represents p (multiple X n)) :
    p521.p521_jscalarmul_loop2_loop0 ⟨0#i32, 5#i32⟩ p
      ⦃ r => Represents r (multiple X (32 * n)) ⦄ := by
  unfold p521.p521_jscalarmul_loop2_loop0
  apply loop.spec_decr_nat (fun q => (5 - q.1.start.val).toNat)
    (fun q => q.1.end.val = 5 ∧ 0 ≤ q.1.start.val ∧ q.1.start.val ≤ 5 ∧
      Represents q.2 (multiple X (2 ^ q.1.start.val.toNat * n)))
  · rintro ⟨it, a⟩ ⟨he, hl, hu, ha⟩
    simp only at he hl hu ha ⊢
    unfold p521.p521_jscalarmul_loop2_loop0.body
    step with next_i32_spec it as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with Represents.double ha as ⟨b, hb⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [multiple_add X] at hb
      rw [show it'.start.val.toNat = it.start.val.toNat + 1 by omega, pow_succ, mul_assoc, two_mul, mul_add]
      exact hb
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val.toNat = 5 by omega] at ha
      exact (WP.spec_ok _).mpr ha
  · exact ⟨rfl, by simp, by simp, by simpa⟩

theorem bounds (k w : Nat) :
    boothD (window k w) ≤ 16 ∧ boothS (window k w) ≤ 1 := by
  have h : window k w < 64 := by unfold window; split <;> omega
  unfold boothD boothS
  split <;> omega

/-- The raw sum is evaluated even when the result is discarded. The first
selection replaces a sum at infinity by the table entry. The second skips
a zero digit, including the negative-zero Booth encoding. -/
private theorem add_window {k w : Nat} (hk : k ≤ n521 / 2) {p q : Triple} {d : U8}
    (hp : Represents p (multiple X (32 * prefixK k (w + 1))))
    (hq : Represents q (multiple X (digit k w))) (hd : d.val = boothD (window k w))
    (it : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    (do
      let sum ← p521.jadd p q
      let z ← p.index_usize 2#usize
      let b ← p521.nonzero z
      let s ← p521.select_point (core.num.U8.wrapping_sub 1#u8 b) sum q
      let f ← p521.nonzero_u8 d
      let u ← p521.select_point f p s
      ok (ControlFlow.cont (it, u) : ControlFlow (_ × Triple) Triple)) ⦃ r =>
      ∃ u, r = ControlFlow.cont (it, u) ∧ Represents u (multiple X (prefixK k w)) ⦄ := by
  obtain ⟨a, ha, he⟩ := hp
  obtain ⟨v, hv, he'⟩ := hq
  step with jadd_spec ha hv as ⟨r, hr⟩
  step as ⟨z, hz⟩
  have h := ha.z
  rw [← getElem!_pos] at hz
  rw [← hz] at h
  step with nonzero_spec h as ⟨b, hb⟩
  have hf : (core.num.U8.wrapping_sub 1#u8 b).val = if a.z = 0 then 1 else 0 := by
    rw [core.num.U8.wrapping_sub_val_eq, hb]; split <;> simp [U8.size, U8.numBits]
  step with select_point_spec _ r q (by rw [hf]; split <;> decide) as ⟨s, hs⟩
  step with nonzero_u8_spec d as ⟨f, ef⟩
  step with select_point_spec f p s (by rw [ef]; split <;> decide) as ⟨out, hout⟩
  refine ⟨out, rfl, ?_⟩
  rw [hout, hs, ef, hf, prefix_step, ← multiple_add, ← he, ← he']
  by_cases hd0 : d.val = 0
  · have h0 : digit k w = 0 := by simp [digit, signed, ← hd, hd0]
    have hn : v.point = none := by rw [he', h0, multiple, zero_zsmul]; rfl
    simp only [hd0, ↓reduceIte, hn, p521Add, rind.spec.nist.add]
    exact ⟨_, ha, by cases a.point <;> rfl⟩
  have hn : digit k w ≠ 0 := by unfold digit signed; rw [← hd]; split <;> omega
  by_cases haz : a.z = 0
  · have h0 : a.point = none := by simp [rind.spec.nist.Jacobian.point, haz]
    simp only [hd0, ↓reduceIte, haz, h0, p521Add, rind.spec.nist.add]
    exact ⟨_, hv, rfl⟩
  have hX : X ≠ 0 := by
    intro hX
    rw [hX, multiple, zsmul_zero] at he
    change a.point = none at he
    simp [rind.spec.nist.Jacobian.point, haz] at he
  have hvz : v.z ≠ 0 := by
    have hne := small_finite hX (digit_abs k w) hn
    rw [← he'] at hne
    simpa [rind.spec.nist.Jacobian.point] using hne
  simp only [hd0, haz, ↓reduceIte]
  exact ⟨_, hr, a.add_point v haz hvz (by rw [he, he']; exact unequal hX _ _ hk hn)⟩

theorem windows_spec (t : Multiples) (bytes : Padded) (k : Nat)
    (ht : Tabulates t X 16)
    (hk : k ≤ n521 / 2) (hb : leNat bytes.val = k) (hp : Represents p (multiple X (prefixK k 104))) :
    p521.p521_jscalarmul_loop2 ⟨⟨0#usize, 104#usize⟩⟩ t bytes p
      ⦃ r => Represents r (multiple X k) ⦄ := by
  unfold p521.p521_jscalarmul_loop2
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 104 ∧
      Represents q.2 (multiple X (prefixK k q.1.iter.end.val)))
  · rintro ⟨it, r⟩ ⟨hs, hu, hr⟩
    simp only at hs hu hr ⊢
    unfold p521.p521_jscalarmul_loop2.body
    step with Naf.rev_next_spec it as ⟨o, it', hs', hnext⟩
    split_ifs at hnext with hlt
    · obtain ⟨rfl, he⟩ := hnext
      simp only
      step with booth_w5_spec bytes it'.iter.end (by omega) as ⟨d, s, hd, hsign⟩
      rw [hb] at hd hsign
      rw [← he] at hr
      step with times32 hr as ⟨q, hq⟩
      step with lookup_spec ht d s (hd ▸ (bounds _ _).1) (hsign ▸ (bounds _ _).2) as ⟨v, hv⟩
      rw [hd, hsign] at hv
      simp only [lift, bind_ok]
      apply WP.spec_mono (add_window hk hq hv hd it')
      rintro _ ⟨u, rfl, hu'⟩
      dsimp only
      exact ⟨by rw [hs', hs], by omega, hu', by omega⟩
    · rw [hnext]
      rw [show it.iter.end.val = 0 by omega, show prefixK k 0 = k by simp [prefixK, borrow]] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hp⟩

end rind.armv7.nist.P521
