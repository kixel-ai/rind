module
public import Rind.Armv7.Nist.Lookup
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The variable-base table contains 1 through 16 times the input.
The signed prefix accumulated above a window includes the borrow from
that window. Five doublings separate the prefix from the next digit. -/

namespace rind.armv7.nist
open low.generic.limb32 rind.spec.comb384

variable {p : Triple} {P : P256Point}

theorem multiples_spec (hp : Represents p P) (hP : p256OnCurve P) (ho : P256OrderOf P) :
    p256.p256_montjscalarmul_loop0 ⟨1#usize, 16#usize⟩ (Array.repeat 16#usize p)
      ⦃ t => Tabulates t P 16 ⦄ := by
  unfold p256.p256_montjscalarmul_loop0
  apply loop.spec_decr_nat (fun q => 16 - q.1.start.val)
    (fun q => q.1.end.val = 16 ∧ 1 ≤ q.1.start.val ∧ q.1.start.val ≤ 16 ∧ Tabulates q.2 P q.1.start.val)
  · rintro ⟨it, t⟩ ⟨he, hl, hu, ht⟩
    simp only at he hl hu ht ⊢
    unfold p256.p256_montjscalarmul_loop0.body
    step as ⟨o, it', ho', he'⟩
    split_ifs at ho' with hlt
    · obtain ⟨rfl, hst⟩ := ho'
      simp only
      step as ⟨m, hm⟩
      apply WP.spec_bind (Pₘ := fun v => Represents v (p256ZPow P (it.start.val + 1 : Nat)))
      · split
        · rename_i hodd
          step as ⟨j, hj⟩
          step as ⟨u, hu'⟩
          have h := ht j.val (by omega)
          rw [← getElem!_pos] at hu'
          rw [← hu'] at h
          apply WP.spec_mono h.double
          intro r hr
          rw [p256Laws.mul_zpow P hP, show ((j.val + 1 : Nat) : Int) + (j.val + 1 : Nat) =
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
          have hn := p256Laws.zpow_ne P hP ho (j.val + 1 : Nat) (0 + 1 : Nat) (by omega)
            (by unfold n256; omega)
          apply WP.spec_mono (h.add h0 (fun heq => (hn heq).elim))
          intro r hr
          rw [p256Laws.mul_zpow P hP, show ((j.val + 1 : Nat) : Int) + (0 + 1 : Nat) =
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
    rw [show k = 0 by omega, zero_add, Nat.cast_one, p256Laws.zpow_one P hP]
    exact hp

def prefixK (k w : Nat) : Nat := k / 32 ^ w + borrow k w

private theorem prefix_step (k w : Nat) :
    (prefixK k w : Int) = 32 * prefixK k (w + 1) + digit k w := by
  unfold prefixK
  rw [digit_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- Reduce the exceptional case of Jacobian addition to the zero prefix.
Even allowing both signs, the difference is too small to wrap mod n. -/
private theorem unequal (hP : p256OnCurve P) (ho : P256OrderOf P) (k w : Nat) (hk : k ≤ n256 / 2)
    (h : p256ZPow P (32 * prefixK k (w + 1)) = p256ZPow P (digit k w)) :
    p256ZPow P (digit k w) = none := by
  have hd := abs_le.mp (digit_abs k w)
  have he := prefix_step k w
  have hm : prefixK k w ≤ k + 1 := Nat.add_le_add (Nat.div_le_self _ _) (borrow_le k w)
  by_cases hz : (32 : Int) * prefixK k (w + 1) = digit k w
  · rw [show digit k w = 0 by omega]
    exact p256Laws.pow_zero P
  · exact (p256Laws.zpow_ne P hP ho _ _ hz (by unfold n256 at hk ⊢; omega) h).elim

private theorem next_i32_spec (r : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r ⦃ (o : Option I32) (r' : core.ops.range.Range I32) =>
      (if r.start.val < r.end.val then o = some r.start ∧ r'.start.val = r.start.val + 1
       else o = none ∧ r'.start = r.start) ∧ r'.end = r.end ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepI32, core.iter.range.IScalarStep]
  simp [liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked]
  by_cases h : r.start.val < r.end.val
  · have hm : r.start.val < I32.max := by scalar_tac
    simp only [h, hm, ↓reduceIte, ↓reduceDIte, bind_ok, WP.spec_ok]
    simp [IScalar.ofInt_val_eq]
  · simp only [h, ↓reduceIte, WP.spec_ok]; simp

private theorem times32 {n : Int} (hP : p256OnCurve P) (hp : Represents p (p256ZPow P n)) :
    p256.p256_montjscalarmul_loop2_loop0 ⟨0#i32, 5#i32⟩ p
      ⦃ r => Represents r (p256ZPow P (32 * n)) ⦄ := by
  unfold p256.p256_montjscalarmul_loop2_loop0
  apply loop.spec_decr_nat (fun q => (5 - q.1.start.val).toNat)
    (fun q => q.1.end.val = 5 ∧ 0 ≤ q.1.start.val ∧ q.1.start.val ≤ 5 ∧
      Represents q.2 (p256ZPow P (2 ^ q.1.start.val.toNat * n)))
  · rintro ⟨it, a⟩ ⟨he, hl, hu, ha⟩
    simp only at he hl hu ha ⊢
    unfold p256.p256_montjscalarmul_loop2_loop0.body
    step with next_i32_spec it as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with Represents.double ha as ⟨b, hb⟩
      refine ⟨by rw [he', he], by omega, by omega, ?_, by omega⟩
      rw [p256Laws.mul_zpow P hP] at hb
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

theorem windows_spec (t : Multiples) (bytes : Padded) (k : Nat)
    (hP : p256OnCurve P) (ho : P256OrderOf P) (ht : Tabulates t P 16)
    (hk : k ≤ n256 / 2) (hb : leNat bytes.val = k) (hp : Represents p (p256ZPow P (prefixK k 51))) :
    p256.p256_montjscalarmul_loop2 ⟨⟨0#usize, 51#usize⟩⟩ t bytes p
      ⦃ r => Represents r (p256Pow P k) ⦄ := by
  unfold p256.p256_montjscalarmul_loop2
  apply loop.spec_decr_nat (fun q => q.1.iter.end.val)
    (fun q => q.1.iter.start.val = 0 ∧ q.1.iter.end.val ≤ 51 ∧
      Represents q.2 (p256ZPow P (prefixK k q.1.iter.end.val)))
  · rintro ⟨it, r⟩ ⟨hs, hu, hr⟩
    simp only at hs hu hr ⊢
    unfold p256.p256_montjscalarmul_loop2.body
    step with Naf.rev_next_spec it as ⟨o, it', hs', hnext⟩
    split_ifs at hnext with hlt
    · obtain ⟨rfl, he⟩ := hnext
      simp only
      step with booth_w5_spec bytes it'.iter.end (by omega) as ⟨d, s, hd, hsign⟩
      rw [hb] at hd hsign
      rw [← he] at hr
      step with times32 hP hr as ⟨q, hq⟩
      step with lookup_spec hP ht d s (hd ▸ (bounds _ _).1) (hsign ▸ (bounds _ _).2) as ⟨v, hv⟩
      rw [hd, hsign] at hv
      step with Represents.add hq hv (unequal hP ho k _ hk) as ⟨u, hu'⟩
      refine ⟨by rw [hs', hs], by omega, ?_, by omega⟩
      rw [p256Laws.mul_zpow P hP] at hu'
      rw [prefix_step]
      exact hu'
    · subst hnext
      rw [show it.iter.end.val = 0 by omega, show prefixK k 0 = k by simp [prefixK, borrow]] at hr
      exact (WP.spec_ok _).mpr hr
  · exact ⟨rfl, by simp, hp⟩

end rind.armv7.nist
