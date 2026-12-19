module
public import Rind.Aarch64.BnMontPass
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

/-- ARM carries the complement of the subtraction borrow. -/
theorem sbc (t n : Digits) (j : Nat) :
    adcV (t j) (~~~n j) (!(borrow t n j)) = diff t n j ∧
    carry (t j) (~~~n j) (!(borrow t n j)) = !(borrow t n (j+1)) := by
  have h := adc_carry (t j) (~~~n j) (!(borrow t n j))
  rw [BitVec.toNat_not] at h
  have := (n j).isLt
  have := (diff t n j).isLt
  have := (adcV (t j) (~~~n j) (!(borrow t n j))).isLt
  have := diff_nat t n j
  have comp (b : Bool) : (!b).toNat + b.toNat = 1 := by cases b <;> rfl
  have := comp (borrow t n j)
  have := comp (borrow t n (j+1))
  constructor
  · apply BitVec.eq_of_toNat_eq; omega
  · have inj (a b : Bool) (e : a.toNat = b.toNat) : a = b := by cases a <;> cases b <;> first | rfl | contradiction
    apply inj; omega

theorem Valid.tz (v : Valid p s) : p.tmp.Disjoint p.dst :=
  fun a ha => v.sep a (v.tmp_in ha)

theorem Valid.zt (v : Valid p s) : p.dst.Disjoint p.tmp :=
  fun a ha hb => v.tz a hb ha

structure SubInv (p : Args) (s : S) (t : Digits) (j : Nat) (u : S) : Prop where
  live : Live p s u
  z : u.vg.gpr .x0 = p.z
  width : u.vg.gpr .x5 = bytes p.k
  top : u.vg.gpr .x19 = t p.k
  count : u.vg.gpr .x21 = bytes (p.k-1-j)
  x : u.vg.gpr .x22 = ptr p.tp (j+1)
  m : u.vg.gpr .x3 = ptr p.m (j+1)
  dst : u.vg.gpr .x1 = ptr p.z j
  a : u.vg.gpr .x23 = t j
  n : u.vg.gpr .x14 = p.n s j
  c : u.vg.c = !(borrow t (p.n s) j)
  tmp : Prefix u.vg.mem p.tp t p.k
  out : Prefix u.vg.mem p.z (diff t (p.n s)) j

theorem sub_head (v : Valid p s) (h : Outer p s p.k t u) :
    ∃ u', Walk .subHead u .subLoop u' [.addr p.tp, .addr p.m] ∧ SubInv p s t 0 u' := by
  have hk := v.small
  have hb := v.big
  have rt := readable (rd_slot v.wt (show 0 < p.k by omega)) s.vg.rd
  have rn := rd_slot v.rm (show 0 < p.k by omega)
  rw [ptr_zero, ← h.live.rd, ← h.live.wr] at rt rn
  have tt := h.tmp 0 (by omega)
  have nn : words u.vg.mem p.m 0 = p.n s 0 := h.live.input v v.sm (by omega)
  rw [words, ptr_zero] at tt nn
  have hs : adcV (bytes p.k) (~~~8#64) true = bytes (p.k-1) := by
    rw [← show bytes p.k - 8 = bytes (p.k-1) from decCount (k := p.k) (j := 0) (by omega)]
    unfold adcV; bv_omega
  have hc : carry (bytes p.k) (~~~8#64) true = true := by
    unfold carry
    apply decide_eq_true
    rw [bytes, BitVec.toNat_ofNat, show (~~~8#64).toNat = 2^64 - 9 from rfl, Bool.toNat_true]
    omega
  unfold adcV at hs
  have hr : ∃ u', execBlock I subHead u = some (u', [.addr p.tp, .addr p.m]) ∧ SubInv p s t 0 u' := by
    apply ex_of_eq
    · mont_run [subHead, show (0 : Fin 4096).val = 0 from rfl, h.live.sp, v.align_tp, h.m, h.width, tt, nn, h.z]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by intro _ hj; omega⟩
      all_goals mont_out [h.live.fp, h.live.sp, h.m, h.z, h.width, h.top, hs, hc, borrow, Bool.not_false, ptr_succ, ptr_zero, Nat.sub_zero]
      all_goals first | exact h.live.regs | exact h.live.mem | exact h.tmp
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .subHead) (b := []) hx rfl, hu⟩

theorem SubInv.store (v : Valid p s) (h : SubInv p s t j u) (hj : j < p.k) :
    let m := u.vg.mem.write (ptr p.z j) 8 (diff t (p.n s) j)
    Safe p s m ∧ Prefix m p.tp t p.k ∧ Prefix m p.z (diff t (p.n s)) (j+1) := by
  have := v.big
  refine ⟨h.live.mem.put (.inr (slot _ hj)) _, ?_, h.out.push (by omega)⟩
  intro i hi
  rw [other_array v.zt hi hj]
  exact h.tmp i hi

def subTrace (p : Args) (j : Nat) : List Leak :=
  [.addr (ptr p.tp (j+1)), .addr (ptr p.m (j+1)), .addr (ptr p.z j), .branch (decide (j+1 < p.k-1))]

theorem sub_step (v : Valid p s) (hj : j < p.k-1) (h : SubInv p s t j u) :
    ∃ u', Walk .subLoop u (atLoop .subLoop .subEnd (j+1) (p.k-1)) u' (subTrace p j) ∧ SubInv p s t (j+1) u' := by
  have rt := readable (rd_slot v.wt (show j+1 < p.k by omega)) s.vg.rd
  have rn := rd_slot v.rm (show j+1 < p.k by omega)
  rw [← h.live.rd, ← h.live.wr] at rt rn
  have wz := rd_slot v.output (show j < p.k by omega)
  rw [← h.live.wr] at wz
  have tt := h.tmp (j+1) (by omega)
  have nn : words u.vg.mem p.m (j+1) = p.n s (j+1) := h.live.input v v.sm (by omega)
  unfold words at tt nn
  obtain ⟨mem, tmp, out⟩ := h.store v (by omega)
  obtain ⟨hd, hc⟩ := sbc t (p.n s) j
  rw [← hd] at mem tmp out
  have hr : ∃ u', execBlock I subLoop u = some (u',
      [.addr (ptr p.tp (j+1)), .addr (ptr p.m (j+1)), .addr (ptr p.z j)]) ∧ SubInv p s t (j+1) u' := by
    apply ex_of_eq
    · mont_run [subLoop, h.a, h.n, h.c, h.x, h.dst, h.m, tt, nn]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals mont_out [h.live.fp, h.live.sp, h.m, h.z, h.width, h.top, h.a, h.n, h.c, h.x, h.dst, h.count, hc]
      all_goals first | exact h.live.regs | exact mem | exact tmp | exact out | exact ptr_add _ _ | exact decCount hj
  obtain ⟨u', hx, hu⟩ := hr
  have := v.big
  exact ⟨u', Walk.one (l := .subLoop) hx (nz_exit (l := .subLoop) (r := .subEnd)
    (by omega : p.k-1 < 2^58) (by omega) hu.count), hu⟩

end rind.aarch64.bn
