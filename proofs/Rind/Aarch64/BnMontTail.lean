module
public import Rind.Aarch64.BnMontPass
@[expose] public section

/-! The last column combines the product streams with the previous top
word. The high half ends up at tp[k-1] and the overflow stays in X19. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
open rind.word64 (mac acc)
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

theorem Pass.tail (r : Pass) (k j : Nat) (hj : j+2 = k) :
    let A := acc (mac (r.a (j+1)) r.b (r.c j).1) (r.t (j+1))
    let x := mulHi (r.n (j+1)) r.q
    let y := r.n (j+1) * r.q
    let c := carry y (r.c j).2 false
    let d := carry (y + (r.c j).2) A.1 false
    r.out k (j+1) = adcV (adcV x (r.t k) c) A.2 d ∧
    r.out k k = bit (carry x (r.t k) c) + bit (carry (adcV x (r.t k) c) A.2 d) := by
  intro A x y c d
  obtain ⟨h1,h2⟩ := high_bound (r.n (j+1)) r.q (r.c j).2 A.1
  have e := high_pair x A.2 (r.t k) c d h1 h2
  have last := r.last j k hj
  have he : (r.f j (r.c j)).2 = (A.2, x + bit c + bit d) := by
    simp only [Pass.f, step, A, x, c, d, y, acc_arm, mac_arm]
  rw [he, ← e] at last
  exact Prod.mk.inj last

theorem Pass.tail0 (r : Pass) (k j : Nat) (hj : j+2 = k) (hz : r.t = fun _ => 0) :
    let A := mac (r.a (j+1)) r.b (r.c j).1
    let N := mac (r.n (j+1)) r.q (r.c j).2
    let d := carry N.1 A.1 false
    r.out k (j+1) = adcV N.2 A.2 d ∧ r.out k k = bit (carry N.2 A.2 d) := by
  have h := r.tail k j hj
  have hc : carry (mulHi (r.n (j+1)) r.q) 0 (carry (r.n (j+1) * r.q) (r.c j).2 false) = false := by
    have := (high_bound (r.n (j+1)) r.q (r.c j).2 0).1
    unfold carry at *
    exact decide_eq_false (by rw [show (0 : W).toNat = 0 from rfl]; omega)
  simp only [hz, acc_zero, hc] at h
  simpa only [mac_arm, adcV, bit, Bool.toNat_false, add_zero, zero_add,
    show BitVec.ofNat 64 0 = (0 : W) from rfl] using h

theorem Pipe.writeLast {r : Pass} (h : Pipe p s i r j u) (v : Valid p s) (hj : j+2 = p.k) :
    let m := (u.vg.mem.write (ptr p.tp j) 8 (r.out p.k j)).write (ptr p.tp j + 8) 8 (r.out p.k (j+1))
    Safe p s m ∧ Prefix m p.tp (r.out p.k) p.k := by
  have := v.big
  have pref := (h.out.push (by omega)).push (by omega)
  rw [ptr_succ, hj] at pref
  refine ⟨?_, pref⟩
  rw [← ptr_succ]
  exact (h.live.mem.put (.inl (slot _ (by omega))) _).put (.inl (slot _ (by omega))) _

theorem first_end (v : Valid p s) (hj : j+2 = p.k)
    (h : Pipe p s 0 (p.pass s 0 (fun _ => 0)) j u) :
    ∃ u', Walk .firstEnd u .outer u' [.addr (ptr p.tp j), .addr (ptr p.tp j + 8)] ∧
      Outer p s 1 ((p.pass s 0 (fun _ => 0)).out p.k) u' := by
  let r := p.pass s 0 (fun _ => 0)
  change Pipe p s 0 r j u at h
  have wt := rd_slot v.wt (show j < p.k by omega)
  have wt' := rd_slot v.wt (show j+1 < p.k by omega)
  rw [ptr_succ] at wt'
  rw [← h.live.wr] at wt wt'
  have nc : u.vg.gpr .x13 = (r.c j).2 := h.nc
  have atp : u.vg.gpr .x22 = ptr p.tp j := h.addr
  have fs := first_f r j rfl
  obtain ⟨mem, pref⟩ := h.writeLast v hj
  obtain ⟨last, top⟩ := r.tail0 p.k j hj rfl
  rw [r.store j p.k (by omega), last] at mem pref
  have hr : ∃ u', execBlock I firstEnd u = some (u', [.addr (ptr p.tp j), .addr (ptr p.tp j + 8)]) ∧
      Outer p s 1 (r.out p.k) u' := by
    apply ex_of_eq
    · mont_run [firstEnd, h.x, h.m, atp, h.ac, nc, h.al, h.ah, h.nl, h.nh, h.width]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals mont_out [h.x, h.m, atp, h.live.fp, h.live.sp, h.z, h.y, h.w, h.width, h.ac, nc,
        h.al, h.ah, h.nl, h.nh, hj, ptr_rewind, top, mac_arm]
      · exact h.live.regs
      · simpa only [fs, step0, mac_arm, acc_arm, adcV, bit] using! mem
      · exact decCount (j := 0) (k := p.k) (by omega)
      · simpa only [fs, step0, mac_arm, acc_arm, adcV, bit] using! pref
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .firstEnd) (b := []) hx rfl, hu⟩

theorem inner_end (v : Valid p s) (hi : i ≠ 0) (hi' : i < p.k) (hj : j+2 = p.k)
    (h : Pipe p s i (p.pass s i t) j u) :
    ∃ u', Walk .innerEnd u (atLoop .outer .subHead (i+1) p.k) u'
      [.addr (ptr p.tp (j+1)), .addr (ptr p.tp j), .addr (ptr p.tp j + 8), .branch (decide (i+1 < p.k))] ∧
      Outer p s (i+1) ((p.pass s i t).out p.k) u' := by
  let r := p.pass s i t
  change Pipe p s i r j u at h
  have wt := rd_slot v.wt (show j < p.k by omega)
  have wt' := rd_slot v.wt (show j+1 < p.k by omega)
  rw [← h.live.wr] at wt wt'
  have rt := readable wt' u.vg.rd
  rw [ptr_succ] at wt'
  obtain ⟨ttop, cnt, old⟩ := h.prev hi
  have tt : u.vg.mem.read (ptr p.tp (j+1)) 8 = r.t (j+1) := old _ (by omega) (by omega)
  have nc := h.nc
  have atp := h.addr
  rw [ite_eq_right hi] at nc atp
  unfold bit at nc
  have back : ptr p.tp (j+1) + BitVec.ofNat 64 (8 : Fin 256).val - BitVec.ofNat 64 (8*(2 : Fin 65).val) =
      ptr p.tp j := ptr_back _ _
  obtain ⟨mem, pref⟩ := h.writeLast v hj
  obtain ⟨last, top⟩ := r.tail p.k j hj
  rw [r.store j p.k (by omega), last] at mem pref
  have hr : ∃ u', execBlock I innerEnd u = some (u',
      [.addr (ptr p.tp (j+1)), .addr (ptr p.tp j), .addr (ptr p.tp j + 8)]) ∧
      Outer p s (i+1) (r.out p.k) u' := by
    apply ex_of_eq
    · mont_run [innerEnd, h.x, h.m, atp, h.ac, nc, h.al, h.ah, h.nl, h.nh, h.width, tt, ttop, back]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals mont_out [h.x, h.m, atp, h.live.fp, h.live.sp, h.z, h.y, h.w, h.width, h.ac, nc, cnt,
        h.al, h.ah, h.nl, h.nh, hj, ptr_rewind, top, mac_arm, acc_arm, back, ttop]
      · exact h.live.regs
      · simpa only [Pass.f, step, mac_arm, acc_arm, adcV, bit] using! mem
      · simpa only [Pass.f, step, mac_arm, acc_arm, adcV, bit] using! pref
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .innerEnd) hx (nz_exit (l := .outer) (r := .subHead) v.big
    (Nat.succ_le_of_lt hi') hu.count), hu⟩

end rind.aarch64.bn
