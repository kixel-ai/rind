module
public import Rind.Aarch64.BnMont4xChunk
@[expose] public section

/-! The end of a row stores its last four words, rewinds the operands and
fetches the next word of y, until Y reaches the saved end. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {s u u' : S} {i j r c : Nat} {t T : Digits}

theorem Result.start (a b n : Digits) (k : Nat) : Result a b n (fun _ => 0) k 0 := by
  refine ⟨0, by decide, ?_⟩
  rw [val_zero, show val b 0 = 0 from rfl, Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]

def pair (a : Addr) (e : Nat) : List Leak := [.addr (ptr a e), .addr (ptr a (e+1))]

def proceedTrace (p : Args) : List Leak :=
  [.branch true, .addr (ptr p.y 4)] ++ limbs p.x 0 ++ pair p.low p.k ++ pair p.low 4 ++
    pair p.low (p.k+2) ++ pair p.low 6 ++ limbs p.m 0

theorem first_row_end (v : Valid4 p s) (hc : 4*c+8 = p.k) (h : TailInv p s true 0 t c 4 u) :
    ∃ u' t', Walk .mulTestProceed u .mulRed u' (proceedTrace p) ∧ RedInv p s false 4 t' 0 u' ∧
      Result (p.a s) (p.b s) (p.n s) t' p.k 4 := by
  obtain ⟨T, H, sv, _, _, eq⟩ := h.held
  obtain ⟨a, ha, f, mem, cf, x0, x11⟩ := test_core true u
  have row := h.row.frame (f.mono (by decide) (by decide) : Frame u a [] rowClob)
  have small : (u.vg.gpr .x0).toNat ≤ 1 := h.small
  have rest := (f.gpr .x10 (by decide)).trans (h.rest (by decide))
  rw [hc, Nat.sub_self] at rest
  have ex := z4_exit (l := .mulProceed) (r := .mulFirstNext) (E := 0) (by decide) rest
  have m := (f.gpr .x3 (by decide)).trans h.m
  have out := (f.gpr .x26 (by decide)).trans h.out
  have nib := (f.gpr .x28 (by decide)).trans h.nib
  rw [show 4*c+4+4 = p.k by omega] at out
  rw [hc] at m
  have rm := ptr_rewind0 p.m p.k
  rw [ite_eq_left rfl, h.row.xe, h.row.width, ptr_rewind0] at x11
  rw [ite_eq_left rfl] at x0
  rw [← mem] at H
  obtain ⟨cm, am⟩ := ptr_wrap v.mw
  have acc := row.base.access v
  have al := v.align_low
  have sp := row.base.sp
  have hk : 8 ≤ p.k := by omega
  obtain ⟨H2, g4, g5, g6, g7⟩ := H.spill v hk (a.vg.gpr .x19) (a.vg.gpr .x20) (a.vg.gpr .x21) (a.vg.gpr .x22)
  have width := row.width
  have y := row.y
  let top := u.vg.gpr .x0 + bit u.vg.c
  let t' := rowOut p T (a.vg.gpr .x19) (a.vg.gpr .x20) (a.vg.gpr .x21) (a.vg.gpr .x22) top
  have run : ∃ u', execBlock I mulProceed a = some (u', (proceedTrace p).tail) ∧ RedInv p s false 4 t' 0 u' := by
    apply ex_of_eq
    · four_run [mulProceed, x11, m, width, y, out, sp, al, rm]
    · rfl
    · have fourA := H.fourA v (e := 0) (by omega)
      have fourN := H2.fourN v (e := 0) (by omega)
      have readB := H.readB v (i := 4) (by omega)
      simp only [Nat.zero_add, high_zero] at fourA fourN
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, by intro h; contradiction⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by intro h; contradiction, put4 T p.k (a.vg.gpr .x19) (a.vg.gpr .x20) (a.vg.gpr .x21) (a.vg.gpr .x22),
        ?_, sv.put4 le_rfl _ _ _ _, fun _ j h4 hj => rowOut_old h4 hj, ?_⟩
      · four_out [nib]; exact row.base.v
      · four_out [nib]; exact row.base.oth
      · four_out [nib]; exact row.base.fp
      · four_out [sp]
      · four_out [nib]; exact row.w
      · four_out [width]
      · four_out [nib]; exact row.xe
      · four_out [y]
      · intro _; four_out [x0, cf]; exact rowOut_top.symm
      · four_out [x11]
      · four_out [m, width, rm, am]
      · four_out [x11]; exact fourA
      · four_out [m, width, rm]; exact fourN
      · four_out [y]; exact readB
      · four_out [nib]
      · four_out [sp]
      · four_out [nib]; decide
      · four_out [out]; exact H2
      · apply RedEq.init
        have e4 : Four t' (T 4) (T 5) (T 6) (T 7) :=
          ⟨(rowOut_four (j := 0) hk (by decide)).symm, (rowOut_four (j := 1) hk (by decide)).symm,
            (rowOut_four (j := 2) hk (by decide)).symm, (rowOut_four (j := 3) hk (by decide)).symm⟩
        rw [← e4.quad]
        four_out [win, out, m, width, rm, cm, g4, g5, g6, g7]
        rfl
  obtain ⟨u', hx, hu⟩ := run
  refine ⟨u', t', Walk.trans (Walk.one (l := .mulTestProceed) ha ex) (Walk.go (l := .mulProceed) hx rfl), hu, ?_⟩
  refine row_result hc ?_ eq ?_
  · rw [h.row.zero rfl]; exact Result.start _ _ _ _
  · rw [h.row.zero rfl, win, f.gpr .x19 (by decide), f.gpr .x20 (by decide), f.gpr .x21 (by decide),
      f.gpr .x22 (by decide), add_bit _ _ (by omega)]
    rfl

/-- The accumulator between rows, with its lowest four words in registers. -/
structure Between (p : Args) (s : S) (r : Nat) (t : Digits) (u : S) : Prop where
  row : Row p s false r t u
  x : u.vg.gpr .x1 = ptr p.x 0
  m : u.vg.gpr .x3 = ptr p.m 4
  n : Four (p.n s) (u.vg.gpr .x14) (u.vg.gpr .x15) (u.vg.gpr .x16) (u.vg.gpr .x17)
  acc : Four t (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
  z : u.vg.gpr .x12 = p.z
  nib : u.vg.gpr .x28 = bytes 0
  held : ∃ T, Held p s u.vg.mem T (out0 p s) ∧ Saved p s T ∧ ∀ j, 4 ≤ j → j < p.k+4 → T j = t (j-4)

theorem zf_flagsAdd (g : VG.AArch64.State) (a b : W) (c : Bool) :
    (g.flagsAdd a b c).zf = decide (adcV a b c = 0) := rfl

theorem ptr_eq (a : Addr) (hi : i < 2^59) (hj : j < 2^59) :
    decide (adcV (ptr a i) (~~~ptr a j) true = 0) = decide (i = j) := by
  apply decide_eq_decide.mpr
  have hs : adcV (ptr a i) (~~~ptr a j) true = bytes i - bytes j := by
    unfold adcV ptr
    rw [show BitVec.ofNat 64 true.toNat = 1#64 from rfl]
    bv_omega
  rw [hs]
  constructor
  · intro h
    have he : bytes i = bytes j := by
      generalize bytes i = x at h ⊢
      generalize bytes j = y at h ⊢
      bv_omega
    have := congrArg BitVec.toNat he
    rw [bytes, bytes, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; exact BitVec.sub_self _

def breakTrace (p : Args) (r : Nat) : List Leak :=
  [.branch true] ++ pair p.low (p.k+16) ++ pair p.low p.k ++ pair p.low 4 ++ pair p.low (p.k+2) ++
    pair p.low 6 ++ limbs p.m 0 ++ [.branch (decide (r+4 = p.k))]

theorem row_end (v : Valid4 p s) (hc : 4*c+8 = p.k) (hr : r+4 ≤ p.k) (h : TailInv p s false r t c 4 u)
    (res : Result (p.a s) (p.b s) (p.n s) t p.k r) :
    ∃ u' t', Walk .mulTestBreak u (if r+4 = p.k then .mulPost else .mulNext) u' (breakTrace p r) ∧
      Between p s (r+4) t' u' ∧ Result (p.a s) (p.b s) (p.n s) t' p.k (r+4) := by
  obtain ⟨T, H, sv, _, _, eq⟩ := h.held
  obtain ⟨a, ha, f, mem, cf, x0, x11⟩ := test_core false u
  have row := h.row.frame (f.mono (by decide) (by decide) : Frame u a [] rowClob)
  have small : (u.vg.gpr .x0).toNat ≤ 1 := h.small
  have rest := (f.gpr .x10 (by decide)).trans (h.rest (by decide))
  rw [hc, Nat.sub_self] at rest
  have ex := z4_exit (l := .mulBreak) (r := .mulTailNext) (E := 0) (by decide) rest
  have x := (f.gpr .x1 (by decide)).trans h.x
  have out := (f.gpr .x26 (by decide)).trans h.out
  have nib := (f.gpr .x28 (by decide)).trans h.nib
  rw [show 4*c+4+4 = p.k by omega] at out
  rw [hc] at x
  have rx := ptr_rewind0 p.x p.k
  simp only [Bool.false_eq_true, ↓reduceIte] at x0 x11
  rw [h.m, hc, h.row.width, ptr_rewind0] at x11
  rw [← mem] at H
  have acc := row.base.access v
  have al := v.align_low
  have sp := row.base.sp
  have fp := row.base.fp
  have hk : 8 ≤ p.k := by omega
  have hb := v.big
  have sz : a.vg.mem.read (ptr p.low (p.k+16)) 8 = p.z := H.saved sv (i := 12) (by decide)
  have sy : a.vg.mem.read (ptr p.low (p.k+17)) 8 = ptr p.y p.k := H.saved sv (i := 13) (by decide)
  have width := row.width
  have y := row.y
  have x30 := row.top rfl
  have cmp := ptr_eq p.y (by omega : r+4 < 2^59) (by omega : p.k < 2^59)
  let c1 := carry (a.vg.gpr .x19) (t p.k) false
  let c2 := carry (a.vg.gpr .x20) 0#64 c1
  let c3 := carry (a.vg.gpr .x21) 0#64 c2
  let c4 := carry (a.vg.gpr .x22) 0#64 c3
  let d0 := adcV (a.vg.gpr .x19) (t p.k) false
  let d1 := adcV (a.vg.gpr .x20) 0#64 c1
  let d2 := adcV (a.vg.gpr .x21) 0#64 c2
  let d3 := adcV (a.vg.gpr .x22) 0#64 c3
  let top := a.vg.gpr .x0 + bit c4
  have sum : quad d0 d1 d2 d3 + 2^256 * c4.toNat = _ := quad_add (a.vg.gpr .x19) (a.vg.gpr .x20)
    (a.vg.gpr .x21) (a.vg.gpr .x22) (t p.k) 0#64 0#64 0#64 false
  obtain ⟨H2, g4, g5, g6, g7⟩ := H.spill v hk d0 d1 d2 d3
  let t' := rowOut p T d0 d1 d2 d3 top
  have run : ∃ u', execBlock I mulBreak a = some (u', pair p.low (p.k+16) ++ pair p.low p.k ++ pair p.low 4 ++
      pair p.low (p.k+2) ++ pair p.low 6 ++ limbs p.m 0) ∧ u'.vg.zf = decide (r+4 = p.k) ∧
      Between p s (r+4) t' u' := by
    apply ex_of_eq
    · four_run [mulBreak, x11, x, width, y, out, sp, fp, al, rx, sz, sy, x30]
    · rfl
    · have fourN := H2.fourN v (e := 0) (by omega)
      simp only [Nat.zero_add, high_zero] at fourN
      refine ⟨?_, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, by intro h; contradiction⟩, ?_, ?_, ?_, ?_, ?_, ?_,
        put4 T p.k d0 d1 d2 d3, ?_, sv.put4 le_rfl _ _ _ _, fun j h4 hj => rowOut_old h4 hj⟩
      · simp only [zf_write, zf_flagsAdd]; exact cmp
      · four_out [nib]; exact row.base.v
      · four_out [nib]; exact row.base.oth
      · four_out [fp]
      · four_out [sp]
      · four_out [nib]; exact row.w
      · four_out [width]
      · four_out [nib]; exact row.xe
      · four_out [y]
      · intro _; four_out [x30]; exact rowOut_top.symm
      · four_out [x, width, rx]
      · four_out [x11]
      · four_out [x11]; exact fourN
      · four_out [nib]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact g4.trans (rowOut_four (j := 0) hk (by decide)).symm
        · exact g5.trans (rowOut_four (j := 1) hk (by decide)).symm
        · exact g6.trans (rowOut_four (j := 2) hk (by decide)).symm
        · exact g7.trans (rowOut_four (j := 3) hk (by decide)).symm
      · four_out [sz]
      · four_out [nib]
      · four_out [out, x30]; exact H2
  obtain ⟨u', hx, zf, hu⟩ := run
  have ex' := eq_exit (l := .mulPost) (r := .mulNext) zf
  simp only [decide_eq_true_eq] at ex'
  refine ⟨u', t', Walk.trans (Walk.one (l := .mulTestBreak) ha ex) (Walk.one (l := .mulBreak) hx ex'), hu, ?_⟩
  refine row_result hc res eq ?_
  have e0 : (a.vg.gpr .x0).toNat = (u.vg.gpr .x0).toNat + u.vg.c.toNat := by rw [x0, add_bit _ _ (by omega)]
  have := Bool.toNat_le u.vg.c
  rw [win, ← f.gpr .x19 (by decide), ← f.gpr .x20 (by decide), ← f.gpr .x21 (by decide),
    ← f.gpr .x22 (by decide), add_bit _ _ (by omega), e0, Nat.mul_add]
  rw [show quad (t p.k) 0#64 0#64 0#64 = (t p.k).toNat from rfl, Bool.toNat_false, Nat.add_zero] at sum
  omega

def nextRowTrace (p : Args) (r : Nat) : List Leak := .addr (ptr p.y r) :: limbs p.x 0

theorem row_next (v : Valid4 p s) (hr : r+4 ≤ p.k) (h : Between p s r t u) :
    ∃ u', Walk .mulNext u .mulRed u' (nextRowTrace p r) ∧ RedInv p s false r t 0 u' := by
  obtain ⟨T, H, sv, old⟩ := h.held
  have row := h.row
  have hk := v.small
  have acc := row.base.access v
  have al := v.align_low
  have sp := row.base.sp
  have y := row.y
  have x := h.x
  obtain ⟨cm, am⟩ := ptr_wrap v.xw
  have run : ∃ u', execBlock I mulNext u = some (u', nextRowTrace p r) ∧ RedInv p s false r t 0 u' := by
    apply ex_of_eq
    · four_run [mulNext, x, y, sp, al]
    · rfl
    · have fourA := H.fourA v (e := 0) (by omega)
      have readB := H.readB v (i := r) (by omega)
      simp only [Nat.zero_add, high_zero] at fourA
      refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, by intro h; contradiction⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by intro h; contradiction, T, ?_, sv, fun _ => old, ?_⟩
      · four_out [x]; exact row.base.v
      · four_out [x]; exact row.base.oth
      · four_out [x]; exact row.base.fp
      · four_out [sp]
      · four_out [x]; exact row.w
      · four_out [x]; exact row.width
      · four_out [x]; exact row.xe
      · four_out [y]
      · intro _; four_out [x]; exact row.top rfl
      · four_out [x, am]
      · four_out [x]; exact h.m
      · four_out [x]; exact fourA
      · four_out [x]; exact h.n
      · four_out [y]; exact readB
      · four_out [x]; exact h.nib
      · four_out [sp]
      · four_out [x]; decide
      · four_out [x]; exact H
      · apply RedEq.init
        rw [← h.acc.quad]
        four_out [win, x, cm]
        rfl
  obtain ⟨u', hx, hu⟩ := run
  exact ⟨u', Walk.go (l := .mulNext) hx rfl, hu⟩

/-! ## All rows -/

def foldTrace (p : Args) (q : Nat) : List Leak :=
  bodyTrace p false (4*q) ++ (breakTrace p (4*q) ++ if 4*q+4 = p.k then [] else nextRowTrace p (4*q+4))

def Rows (p : Args) (s : S) (q : Nat) (u : S) : Prop :=
  ∃ t, (if 4*q = p.k then Between p s (4*q) t u else RedInv p s false (4*q) t 0 u) ∧
    Result (p.a s) (p.b s) (p.n s) t p.k (4*q)

theorem rows_step (v : Valid4 p s) (hk : 8 ≤ p.k) {q : Nat} (hq : q < p.k/4) (h : Rows p s q u) :
    ∃ u', Walk .mulRed u (atLoop .mulRed .mulPost (q+1) (p.k/4)) u' (foldTrace p q) ∧ Rows p s (q+1) u' := by
  have h4 := v.four
  obtain ⟨t, h, res⟩ := h
  rw [ite_eq_right (by omega)] at h
  obtain ⟨a, ha, ia⟩ := row_body v hk (by omega) h
  obtain ⟨b, t', hb, ib, res'⟩ := row_end v (by omega) (by omega) ia res
  by_cases last : 4*q+4 = p.k
  · rw [ite_eq_left last] at hb
    refine ⟨b, ?_, t', ?_, res'⟩
    · rw [atLoop, ite_eq_right (by omega), foldTrace,ite_eq_left last, List.append_nil]
      exact Walk.trans ha hb
    · rw [ite_eq_left (by omega)]; exact ib
  · rw [ite_eq_right last] at hb
    obtain ⟨d, hd, id⟩ := row_next v (by omega) ib
    refine ⟨d, ?_, t', ?_, res'⟩
    · rw [atLoop, ite_eq_left (by omega), foldTrace,ite_eq_right last]
      exact Walk.trans ha (Walk.trans hb hd)
    · rw [ite_eq_right (by omega)]; exact id

def productTrace (p : Args) : List Leak :=
  bodyTrace p true 0 ++ (proceedTrace p ++ traces (foldTrace p) 1 (p.k/4-1))

/-- Every row, for widths of at least eight words. -/
theorem product (v : Valid4 p s) (hk : 8 ≤ p.k) (h : RedInv p s true 0 t 0 u) :
    ∃ u' t', Walk .mulFirst u .mulPost u' (productTrace p) ∧ Between p s p.k t' u' ∧
      Result (p.a s) (p.b s) (p.n s) t' p.k p.k := by
  have h4 := v.four
  obtain ⟨a, ha, ia⟩ := row_body v hk (by omega) h
  obtain ⟨b, t1, hb, ib, r1⟩ := first_row_end v (by omega) ia
  obtain ⟨d, hd, t', id, res⟩ := walk_loop .mulRed .mulPost (Rows p s) (foldTrace p) (p.k/4)
    (fun _ _ hq h => rows_step v hk hq h) 1 (by omega)
    ⟨t1, by rw [ite_eq_right (by omega)]; exact ib, r1⟩
  rw [atLoop, ite_eq_left (by omega)] at hd
  rw [ite_eq_left (by omega), show 4*(p.k/4) = p.k by omega] at id
  rw [show 4*(p.k/4) = p.k by omega] at res
  exact ⟨d, t', Walk.trans ha (Walk.trans hb hd), id, res⟩

end rind.aarch64.bn
