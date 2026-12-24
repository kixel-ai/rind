module
public import Rind.Armv7.Nist.P384.Precomp
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.comb384 rind.armv7.nist

/-! Variable-base multiplication uses the same 77 signed windows as
the comb, but the rows are Jacobian multiples of the peer point. -/

namespace rind.armv7.P384
open mid.p384
set_option exponentiation.threshold 400

private theorem rep_neg (P : nist.Point) (x y z : Nat) (h : p384Represents P (x, y, z)) :
    p384Represents (p384Neg P) (x, (p384 - y) % p384, z) := by
  obtain ⟨hx, hy, hz, rfl⟩ := h
  refine ⟨hx, Nat.mod_lt _ p384_pos, hz, ?_⟩
  simp only [ofJacobian_dec, dec_neg y hy, neg_mul, p384Neg]
  split <;> simp [nist.neg, neg_val]

private theorem maybe_negate_jac (pt : JacobianMontPoint) (sign : U8) (P : nist.Point)
    (hp : jrep P pt) :
    JacobianMontPoint.maybe_negate_y pt sign ⦃ r =>
      jrep (if sign.val = 0 then P else p384Neg P) r ⦄ := by
  unfold JacobianMontPoint.maybe_negate_y
  have hl : pt.xyz.val.length = 18 := pt.xyz.property
  step as ⟨fy, hfy⟩
  step with fe_negate_spec fy (by rw [hfy]; exact hp.2.1) as ⟨ny, hny⟩
  step as ⟨sel, hsel⟩
  step*
  · simp [JacobianMontPoint.Y]
  · simp [JacobianMontPoint.Y]
  · simp [s_post1, s1_post, JacobianMontPoint.Y]
  · have hs : sel.val.length = 6 := sel.property
    have hv : (index_mut_back s2).val = pt.xyz.val.take 6 ++ sel.val ++ pt.xyz.val.drop 12 := by
      rw [s_post2, s2_post, s1_post, Array.val_to_slice]
      simp [JacobianMontPoint.Y, List.setSlice!, hl, hs]
    rw [jrep, hv, tripleNat6_append _ _ (by simp [hs, hl]) (by simp [hl]),
      pairNat6_append _ _ (by simp [hl]) hs]
    have he : (pt.xyz.val.drop 12).take 6 = pt.xyz.val.drop 12 :=
      List.take_of_length_le (by simp [hl])
    unfold jrep at hp
    simp only [tripleNat6, he] at hp hfy
    change p384Represents _ (_, feNat sel, _)
    rw [hsel]
    split
    · rw [hfy]; exact hp
    · rw [hny, hfy]; exact rep_neg _ _ _ _ hp

private theorem lookup_w5_spec {X : p384Curve.Point} {t : W5Table} (ht : TabulatedW5 X t)
    (d s : U8) (hd : d.val ≤ 16) :
    JacobianMontPoint.lookup_w5 t d s ⦃ r => jrep (gpt X (signed d.val s.val)) r ⦄ := by
  unfold JacobianMontPoint.lookup_w5
  step as ⟨p, _⟩
  simp only [lift, bind_ok]
  step with nist.P384.bignum_jac_point_select_p384_spec p.xyz t.to_slice d (by simp) as ⟨a, ha⟩
  have hr : jrep (gpt X (d.val : Int)) ⟨a⟩ := by
    rw [jrep, ha, Array.val_to_slice]
    split
    · rename_i h
      have he := ht (d.val - 1) (by omega)
      rwa [Nat.sub_add_cancel h.1] at he
    · rename_i h
      rw [show d.val = 0 by omega, Nat.cast_zero, gpt, zero_zsmul]
      exact ⟨p384_pos, p384_pos, p384_pos, rfl⟩
  apply WP.spec_mono (maybe_negate_jac _ s _ hr)
  intro r h
  unfold signed
  split_ifs at h ⊢
  · exact h
  · rw [gpt, neg_zsmul, ← nist.neg_fromM]; exact h

private theorem top (k : Nat) (hk : k < n384) :
    boothD (window k 76) = prefixK k 76 := by
  unfold boothD window prefixK borrow
  norm_num
  unfold n384 at hk
  split <;> omega

private theorem add_digit {X : p384Curve.Point} (hX : addOrderOf X = n384)
    {k w : Nat} (hk : k < n384) {p q : JacobianMontPoint}
    (hp : jrep (gpt X (32 * prefixK k (w + 1))) p) (hq : jrep (gpt X (digit k w)) q) :
    JacobianMontPoint.add_inplace p q ⦃ r => jrep (gpt X (prefixK k w)) r ⦄ := by
  unfold JacobianMontPoint.add_inplace
  step as ⟨inf, _⟩
  step with nist.P384.p384_montjadd_spec inf.xyz p.xyz q.xyz hp hq as ⟨b, hb⟩
  rw [prefix_step, gpt, add_zsmul, ← nist.fromM_add]
  apply hb
  intro he
  by_cases hd : digit k w = 0
  · rw [hd, gpt, zero_zsmul]; rfl
  · exact (gpt_ne X hX _ _ (prefix_ne k w hk hd) he).elim

private theorem windows_spec (h : Runs) {X : p384Curve.Point} (hX : addOrderOf X = n384)
    {k : Nat} (hk : k < n384) {t : W5Table} (ht : TabulatedW5 X t)
    {a : Std.Array (U8 × U8) 77#usize} (ha : WindowsOk k a 77)
    {p : JacobianMontPoint} (hp : jrep (gpt X (prefixK k 76)) p) :
    JacobianMontPoint.multiply_loop ⟨⟨0#usize, 76#usize⟩⟩ t a p
      ⦃ r => jrep (gpt X k) r ⦄ := by
  unfold JacobianMontPoint.multiply_loop
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 76 ∧
      jrep (gpt X (prefixK k q.1.iter.end.val)) q.2)
  · rintro ⟨it, r⟩ ⟨hs, hu, hr⟩
    simp only at hs hu hr ⊢
    unfold JacobianMontPoint.multiply_loop.body
    step with Naf.rev_next_spec it as ⟨o, it', hs', hnext⟩
    split_ifs at hnext with hlt
    · obtain ⟨rfl, he⟩ := hnext
      simp only [JacobianMontPoint.double_inplace_n]
      rw [← he] at hr
      step with double_inplace_n_spec h ⟨0#usize, 5#usize⟩ r _ hr (by simp) as ⟨q, hq⟩
      rw [iterate_double] at hq
      step with Std.Array.index_usize_spec a it'.iter.end (by simp; omega) as ⟨ds, hds⟩
      obtain ⟨d, s⟩ := ds
      rw [← getElem!_pos] at hds
      have hw := ha it'.iter.end.val (by omega)
      rw [← hds] at hw
      obtain ⟨hd, hsign⟩ := hw
      simp only at hd hsign
      step with lookup_w5_spec ht d s (by rw [hd]; exact boothD_le _ (window_lt _ _)) as ⟨v, hv⟩
      rw [hd, hsign] at hv
      step with add_digit (w := it'.iter.end.val) hX hk hq hv as ⟨u, hu'⟩
      exact ⟨by rw [hs', hs], by omega, hu', by omega⟩
    · subst hnext
      rw [show it.iter.end.val = 0 by omega, show prefixK k 0 = k by simp [prefixK, borrow]] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hp⟩

/-- The reduced scalar keeps each nonzero digit distinct from the
shifted prefix, as required by the incomplete addition formula. -/
theorem multiply_spec (h : Runs) (k : Scalar) (pt : AffineMontPoint) (P : nist.Point)
    (hP : p384OnCurve P) (hrep : p384Represents2 P (pairNat6 pt.xy.val)) (hk : wordsNat k.val < n384) :
    JacobianMontPoint.multiply k pt ⦃ j =>
      p384Represents (p384Pow P (wordsNat k.val)) (tripleNat6 j.xyz.val) ⦄ := by
  obtain ⟨X, rfl⟩ := p384_exists_fromM P hP
  have hx : X ≠ 0 := by
    intro h0
    subst X
    have := show some _ = (none : nist.Point) from hrep.2.2
    contradiction
  obtain ⟨G, -, hg, hn⟩ := p384_fromM_G
  have hX : addOrderOf X = n384 :=
    rind.spec.nist.addOrderOf_eq p384_noRoot (by unfold p384 n384; decide) hg hn hx
  unfold JacobianMontPoint.multiply
  step with precomp_spec hX pt hrep as ⟨t, ht⟩
  step with booth_w5_spec k as ⟨a, ha⟩
  step with Std.Array.index_usize_spec a 76#usize (by simp) as ⟨d, s, hds⟩
  rw [← getElem!_pos] at hds
  have hd := (ha 76 (by decide)).1
  rw [← hds] at hd
  simp only at hd
  step with lookup_w5_spec ht d 0#u8 (by rw [hd]; exact boothD_le _ (window_lt _ _)) as ⟨p, hp⟩
  simp only [signed, ite_true, hd, top _ hk] at hp
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  apply WP.spec_mono (windows_spec h hX hk ht ha hp)
  intro r hr
  rw [p384Pow, nist.pow_fromM, ← natCast_zsmul]
  exact hr

end rind.armv7.P384
