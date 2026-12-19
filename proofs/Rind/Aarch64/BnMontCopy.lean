module
public import Rind.Aarch64.BnMontSub
@[expose] public section

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

variable {p : Args} {s u : S} {i j : Nat} {t : Digits}

/-- The final SBCS against XZR leaves C set precisely when the extended
subtraction did not borrow. CSEL uses the opposite condition. -/
def noBorrow (t n : Digits) (k : Nat) := carry (t k) (~~~0#64) (!(borrow t n k))
def chosen (t n : Digits) (k i : Nat) := if !(noBorrow t n k) then t i else diff t n i

structure CopyInv (p : Args) (s : S) (t : Digits) (j : Nat) (u : S) : Prop where
  live : Live p s u
  count : u.vg.gpr .x5 = bytes (p.k-1-j)
  x : u.vg.gpr .x22 = ptr p.tp (j+1)
  z : u.vg.gpr .x0 = ptr p.z (j+1)
  a : u.vg.gpr .x23 = t j
  d : u.vg.gpr .x8 = diff t (p.n s) j
  c : u.vg.c = noBorrow t (p.n s) p.k
  tmp : Suffix u.vg.mem p.tp t j p.k
  dst : Suffix u.vg.mem p.z (diff t (p.n s)) j p.k
  out : Prefix u.vg.mem p.z (chosen t (p.n s) p.k) j

theorem sub_end (v : Valid p s) (hj : j+1 = p.k) (h : SubInv p s t j u) :
    ∃ u', Walk .subEnd u .copyLoop u' [.addr (ptr p.z j), .addr p.tp, .addr p.z] ∧
      CopyInv p s t 0 u' := by
  have hk := v.small
  have wz := rd_slot v.output (show j < p.k by omega)
  rw [← h.live.wr] at wz
  have rt := readable (rd_slot v.wt (show 0 < p.k by omega)) s.vg.rd
  have rz := readable (rd_slot v.output (show 0 < p.k by omega)) s.vg.rd
  rw [ptr_zero, ← h.live.rd, ← h.live.wr] at rt rz
  obtain ⟨mem, tmp, dst⟩ := h.store v (by omega)
  rw [hj] at dst
  have tt := tmp 0 (by omega)
  have dd := dst 0 (by omega)
  rw [words, ptr_zero] at tt dd
  obtain ⟨hd, hc⟩ := sbc t (p.n s) j
  rw [hj] at hc
  have hr : ∃ u', execBlock I subEnd u = some (u', [.addr (ptr p.z j), .addr p.tp, .addr p.z]) ∧
      CopyInv p s t 0 u' := by
    apply ex_of_eq
    · mont_run [subEnd, h.a, h.n, h.c, h.dst, h.live.sp, v.align_tp, h.z, hd, hc, tt, dd,
        show (0 : Fin 4096).val = 0 from rfl]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by intro _ hi; omega⟩
      all_goals mont_out [h.live.fp, h.live.sp, h.z, h.width, h.top, h.a, h.n, h.c, h.dst, hc,
        ptr_succ, ptr_zero, Nat.sub_zero, noBorrow]
      · exact h.live.regs
      · exact mem
      · exact decCount (k := p.k) (j := 0) (by omega)
      · exact fun i _ hi => tmp i hi
      · exact fun i _ hi => dst i hi
  obtain ⟨u', hx, hu⟩ := hr
  exact ⟨u', Walk.one (l := .subEnd) (b := []) hx rfl, hu⟩

theorem CopyInv.store (v : Valid p s) (h : CopyInv p s t j u) (hj : j < p.k) :
    let m := (u.vg.mem.write (ptr p.tp j) 8 0).write (ptr p.z j) 8 (chosen t (p.n s) p.k j)
    Safe p s m ∧ Prefix m p.z (chosen t (p.n s) p.k) (j+1) ∧
      Suffix m p.tp t (j+1) p.k ∧ Suffix m p.z (diff t (p.n s)) (j+1) p.k := by
  have := v.big
  have tmp := h.tmp.push v.big hj 0
  have hz (i : Nat) (hi : i < p.k) :=
    other_array (m := u.vg.mem) v.tz hi hj 0
  refine ⟨(h.live.mem.put (.inl (slot _ hj)) _).put (.inr (slot _ hj)) _, ?_, ?_, ?_⟩
  · apply Prefix.push _ (by omega)
    intro i hi
    rw [hz i (by omega)]
    exact h.out i hi
  · intro i hi hi'
    rw [other_array v.zt hi' hj]
    exact tmp i hi hi'
  · apply Suffix.push _ v.big hj
    intro i hi hi'
    rw [hz i hi']
    exact h.dst i hi hi'

def copyTrace (p : Args) (j : Nat) : List Leak :=
  [.addr (ptr p.tp (j+1)), .addr (ptr p.z (j+1)), .addr (ptr p.tp j), .addr (ptr p.z j),
    .branch (decide (j+1 < p.k-1))]

theorem copy_step (v : Valid p s) (hj : j < p.k-1) (h : CopyInv p s t j u) :
    ∃ u', Walk .copyLoop u (atLoop .copyLoop .done (j+1) (p.k-1)) u' (copyTrace p j) ∧
      CopyInv p s t (j+1) u' := by
  have rt := readable (rd_slot v.wt (show j+1 < p.k by omega)) s.vg.rd
  have rz := readable (rd_slot v.output (show j+1 < p.k by omega)) s.vg.rd
  rw [← h.live.rd, ← h.live.wr] at rt rz
  have wz := rd_slot v.output (show j < p.k by omega)
  have wt := rd_slot v.wt (show j < p.k by omega)
  rw [← h.live.wr] at wz wt
  have tt := h.tmp (j+1) (by omega) (by omega)
  have dd := h.dst (j+1) (by omega) (by omega)
  unfold words at tt dd
  obtain ⟨mem, out, tmp, dst⟩ := h.store v (by omega)
  have back (a : Addr) : ptr a (j+1) + BitVec.ofNat 64 (8 : Fin 256).val -
      BitVec.ofNat 64 (16 : Fin 257).val = ptr a j := ptr_back _ _
  have hr : ∃ u', execBlock I copyLoop u = some (u',
      [.addr (ptr p.tp (j+1)), .addr (ptr p.z (j+1)), .addr (ptr p.tp j), .addr (ptr p.z j)]) ∧
      CopyInv p s t (j+1) u' := by
    apply ex_of_eq
    · mont_run [copyLoop, h.a, h.d, h.c, h.x, h.z, tt, dd, back]
    · rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals mont_out [h.live.fp, h.live.sp, h.z, h.a, h.d, h.c, h.x, h.count, back, CondCode.holds]
      · exact h.live.regs
      · exact mem
      · exact decCount hj
      · exact ptr_add _ _
      · exact ptr_add _ _
      · exact tmp
      · exact dst
      · exact out
  obtain ⟨u', hx, hu⟩ := hr
  have := v.big
  exact ⟨u', Walk.one (l := .copyLoop) hx (nz_exit (l := .copyLoop) (r := .done)
    (by omega : p.k-1 < 2^58) (by omega) hu.count), hu⟩

end rind.aarch64.bn
