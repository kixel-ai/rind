module
public import Rind.Aarch64.BnMont4xStep
@[expose] public section

/-! A row folds four words of y into the accumulator. Its first four limbs
choose the quotient words and the later chunks store the new accumulator
four slots lower. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {s u u' : S} {i j r c : Nat} {t : Digits} {fst : Bool}

def rowClob : List Reg :=
  [.x0, .x1, .x3, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28]

/-- What stays put through a row over y from word r. -/
structure Row (p : Args) (s : S) (fst : Bool) (r : Nat) (t : Digits) (u : S) : Prop where
  base : Base p s u
  w : u.vg.gpr .x4 = p.w s
  width : u.vg.gpr .x5 = bytes p.k
  xe : u.vg.gpr .x27 = ptr p.x p.k
  y : u.vg.gpr .x2 = ptr p.y r
  top : fst = false → u.vg.gpr .x30 = t p.k
  zero : fst = true → t = fun _ => 0

theorem Row.frame (h : Row p s fst r t u) (f : Frame u u' [] rowClob) : Row p s fst r t u' :=
  ⟨h.base.frame f, (f.gpr .x4 (by decide)).trans h.w, (f.gpr .x5 (by decide)).trans h.width,
    (f.gpr .x27 (by decide)).trans h.xe, (f.gpr .x2 (by decide)).trans h.y,
    fun e => (f.gpr .x30 (by decide)).trans (h.top e), h.zero⟩

theorem red_row (f : Frame u u' [] redClob) : Frame u u' [] rowClob := f.mono (by decide) (by decide)

def out0 (p : Args) (s : S) : Digits := words s.vg.mem p.z

structure RedInv (p : Args) (s : S) (fst : Bool) (r : Nat) (t : Digits) (i : Nat) (u : S) : Prop where
  row : Row p s fst r t u
  x : u.vg.gpr .x1 = ptr p.x 4
  m : u.vg.gpr .x3 = ptr p.m 4
  a : Four (p.a s) (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
  n : Four (p.n s) (u.vg.gpr .x14) (u.vg.gpr .x15) (u.vg.gpr .x16) (u.vg.gpr .x17)
  b : u.vg.gpr .x24 = p.b s (r+i%4)
  nib : u.vg.gpr .x28 = bytes (i%4)
  out : u.vg.gpr .x26 = ptr p.low i
  small : (u.vg.gpr .x0).toNat ≤ 1
  rest : fst = true → 1 ≤ i → u.vg.gpr .x10 = bytes (p.k-4)
  held : ∃ T, Held p s u.vg.mem T (out0 p s) ∧ Saved p s T ∧
    (fst = false → ∀ j, 4 ≤ j → j < p.k+4 → T j = t (j-4)) ∧
    RedEq (p.a s) (p.b s) (p.n s) t T r i (win u.vg)

def redEnd : Bool → Label
  | true => .mulTestPost
  | false => .mulTailHead

def redTrace (p : Args) (r i : Nat) : List Leak :=
  [.addr (ptr p.y (r+(i+1)%4)), .addr (ptr p.low i), .branch (decide (i+1 < 4))]

theorem red_step (v : Valid4 p s) (hr : r+4 ≤ p.k) (hi : i < 4) (h : RedInv p s fst r t i u) :
    ∃ u', Walk (redLabel fst) u (atLoop (redLabel fst) (redEnd fst) (i+1) 4) u' (redTrace p r i) ∧
      RedInv p s fst r t (i+1) u' := by
  have hi4 : i%4 = i := Nat.mod_eq_of_lt hi
  have nib := h.nib
  have b := h.b
  rw [hi4] at nib b
  have hk := v.small
  have inv : ((u.vg.gpr .x14).toNat * (u.vg.gpr .x4).toNat + 1) % 2^64 = 0 := by
    rw [h.n.1, h.row.w]; exact low_inv _ _ _ (by omega) v.inverse
  obtain ⟨u', hx, ⟨q, o⟩, rest⟩ := red_core fst (h.row.base.access v) hr hi h.row.y h.out nib
    (h.small.trans (by decide)) inv
  obtain ⟨T, H, sv, old, eq⟩ := h.held
  have g := o.frame.gpr
  refine ⟨u', Walk.one hx ?_, ?_⟩
  · cases fst <;> exact nib_exit hi o.nib
  · refine ⟨h.row.frame (red_row o.frame), (g .x1 (by decide)).trans h.x, (g .x3 (by decide)).trans h.m,
      ?_, ?_, ?_, o.nib, o.out, o.small, ?_, upd T i q, ?_, sv.put (by omega) _, ?_, ?_⟩
    · rw [g .x6 (by decide), g .x7 (by decide), g .x8 (by decide), g .x9 (by decide)]; exact h.a
    · rw [g .x14 (by decide), g .x15 (by decide), g .x16 (by decide), g .x17 (by decide)]; exact h.n
    · exact o.b.trans (H.readB v (by have := Nat.mod_lt (i+1) (by decide : 0 < 4); omega))
    · intro hf _
      rw [rest hf, h.row.xe, h.x]; exact ptr_diff _ hk
    · rw [o.mem]; exact H.put v (by omega) _
    · intro hf j h4 hj
      rw [upd_ne (by omega)]; exact old hf j h4 hj
    · apply eq.step
      have := o.eq
      rwa [b, show quadA u.vg = _ from h.a.quad, show quadN u.vg = _ from h.n.quad] at this

/-- The chunk of limbs from 4c+4. -/
structure TailInv (p : Args) (s : S) (fst : Bool) (r : Nat) (t : Digits) (c i : Nat) (u : S) : Prop where
  row : Row p s fst r t u
  x : u.vg.gpr .x1 = ptr p.x (4*c+8)
  m : u.vg.gpr .x3 = ptr p.m (4*c+8)
  a : Four (high (p.a s) (4*c+4)) (u.vg.gpr .x6) (u.vg.gpr .x7) (u.vg.gpr .x8) (u.vg.gpr .x9)
  n : Four (high (p.n s) (4*c+4)) (u.vg.gpr .x14) (u.vg.gpr .x15) (u.vg.gpr .x16) (u.vg.gpr .x17)
  b : u.vg.gpr .x24 = p.b s (r+i%4)
  nib : u.vg.gpr .x28 = bytes (i%4)
  out : u.vg.gpr .x26 = ptr p.low (4*c+4+i)
  small : (u.vg.gpr .x0).toNat ≤ (if i = 0 then 2 else 1)
  rest : 1 ≤ i → u.vg.gpr .x10 = bytes (p.k-(4*c+8))
  held : ∃ T, Held p s u.vg.mem T (out0 p s) ∧ Saved p s T ∧ u.vg.gpr .x25 = T (i%4) ∧
    (fst = false → ∀ j, 4*c+4+i ≤ j → j < p.k+4 → T j = t (j-4)) ∧
    RowEq (p.a s) (p.b s) (p.n s) t T r c i (win u.vg)

def testLabel : Bool → Label
  | true => .mulTestProceed
  | false => .mulTestBreak

def tailTrace (p : Args) (r c i : Nat) : List Leak :=
  [.addr (ptr p.y (r+(i+1)%4)), .addr (ptr p.low ((i+1)%4)), .addr (ptr p.low (4*c+4+i)),
    .branch (decide (i+1 < 4))]

theorem tail_step (v : Valid4 p s) (hr : r+4 ≤ p.k) (hc : 4*c+8 ≤ p.k) (hi : i < 4)
    (h : TailInv p s fst r t c i u) :
    ∃ u', Walk (tailLabel fst) u (atLoop (tailLabel fst) (testLabel fst) (i+1) 4) u' (tailTrace p r c i) ∧
      TailInv p s fst r t c (i+1) u' := by
  have hi4 : i%4 = i := Nat.mod_eq_of_lt hi
  obtain ⟨T, H, sv, hq, old, eq⟩ := h.held
  have nib := h.nib
  have b := h.b
  rw [hi4] at nib b hq
  have small : (u.vg.gpr .x0).toNat ≤ 2 := h.small.trans (by split <;> decide)
  obtain ⟨u', hx, w, o⟩ := tail_core fst (h.row.base.access v) hr hi (by omega) v.align_low h.row.base.sp
    h.row.y h.out nib small
  have hm := Nat.mod_lt (i+1) (by decide : 0 < 4)
  have g := o.frame.gpr
  refine ⟨u', Walk.one hx ?_, ?_⟩
  · cases fst <;> exact nib_exit hi o.nib
  · refine ⟨h.row.frame (red_row o.frame), (g .x1 (by decide)).trans h.x, (g .x3 (by decide)).trans h.m,
      ?_, ?_, ?_, o.nib, o.out, ?_, ?_, upd T (4*c+4+i) w, ?_, sv.put (by omega) _, ?_, ?_, ?_⟩
    · rw [g .x6 (by decide), g .x7 (by decide), g .x8 (by decide), g .x9 (by decide)]; exact h.a
    · rw [g .x14 (by decide), g .x15 (by decide), g .x16 (by decide), g .x17 (by decide)]; exact h.n
    · exact o.b.trans (H.readB v (by omega))
    · rw [ite_eq_right (by omega)]; exact o.small
    · intro _
      rw [o.rest, h.row.xe, h.x]; exact ptr_diff _ hc
    · rw [o.mem]; exact H.put v (by omega) _
    · rw [o.q, upd_ne (by omega)]; exact H.tmp _ (by omega)
    · intro hf j h4 hj
      rw [upd_ne (by omega)]; exact old hf j (by omega) hj
    · apply eq.step hi
      have := o.eq
      rwa [b, hq, show quadA u.vg = _ from h.a.quad, show quadN u.vg = _ from h.n.quad] at this

/-! ## Moving to the next four limbs -/

def limbs (a : Addr) (e : Nat) : List Leak :=
  [.addr (ptr a e), .addr (ptr a (e+1)), .addr (ptr a (e+2)), .addr (ptr a (e+3))]

structure Loaded (p : Args) (s : S) (e : Nat) (u u' : S) : Prop where
  mem : u'.vg.mem = u.vg.mem
  x : u'.vg.gpr .x1 = ptr p.x (e+4)
  m : u'.vg.gpr .x3 = ptr p.m (e+4)
  a : Four (high (p.a s) e) (u'.vg.gpr .x6) (u'.vg.gpr .x7) (u'.vg.gpr .x8) (u'.vg.gpr .x9)
  n : Four (high (p.n s) e) (u'.vg.gpr .x14) (u'.vg.gpr .x15) (u'.vg.gpr .x16) (u'.vg.gpr .x17)
  b : u'.vg.gpr .x24 = u.vg.gpr .x24
  nib : u'.vg.gpr .x28 = u.vg.gpr .x28
  out : u'.vg.gpr .x26 = u.vg.gpr .x26
  frame : Frame u u' [] rowClob

section
variable {m : Mem} {T Z : Digits} {e : Nat}

theorem Held.fourA (H : Held p s m T Z) (v : Valid4 p s) (he : e+4 ≤ p.k) :
    Four (high (p.a s) e) (m.read (ptr p.x e) 8) (m.read (ptr p.x (e+1)) 8) (m.read (ptr p.x (e+2)) 8)
      (m.read (ptr p.x (e+3)) 8) :=
  ⟨H.readA v (i := e) (by omega), H.readA v (by omega), H.readA v (by omega), H.readA v (by omega)⟩

theorem Held.fourN (H : Held p s m T Z) (v : Valid4 p s) (he : e+4 ≤ p.k) :
    Four (high (p.n s) e) (m.read (ptr p.m e) 8) (m.read (ptr p.m (e+1)) 8) (m.read (ptr p.m (e+2)) 8)
      (m.read (ptr p.m (e+3)) 8) :=
  ⟨H.readN v (i := e) (by omega), H.readN v (by omega), H.readN v (by omega), H.readN v (by omega)⟩

theorem Held.fourT (H : Held p s m T Z) (he : e+4 ≤ p.k+20) :
    Four (high T e) (m.read (ptr p.low e) 8) (m.read (ptr p.low (e+1)) 8) (m.read (ptr p.low (e+2)) 8)
      (m.read (ptr p.low (e+3)) 8) :=
  ⟨H.tmp e (by omega), H.tmp _ (by omega), H.tmp _ (by omega), H.tmp _ (by omega)⟩
end

/-- Both first-row loads, the one at the start also fetching the quotient. -/
def firstLoad : Bool → Label
  | true => .mulFirstTailHead
  | false => .mulFirstNext

def tailLoad : Bool → Label
  | true => .mulTailHead
  | false => .mulTailNext

def quotTrace (p : Args) : Bool → List Leak
  | true => [.addr (ptr p.low 0)]
  | false => []

theorem first_load (start : Bool) (v : Valid4 p s) (b : Base p s u) {T Z : Digits} {e : Nat}
    (H : Held p s u.vg.mem T Z) (he : e+4 ≤ p.k) (x : u.vg.gpr .x1 = ptr p.x e) (m : u.vg.gpr .x3 = ptr p.m e) :
    ∃ u', execBlock I (piece (firstLoad start)).1 u =
        some (u', limbs p.x e ++ quotTrace p start ++ limbs p.m e) ∧
      Loaded p s e u u' ∧ win u'.vg = win u.vg ∧ (u'.vg.gpr .x0 = u.vg.gpr .x0) ∧
      u'.vg.gpr .x25 = (if start then T 0 else u.vg.gpr .x25) := by
  have acc := b.access v
  have al := v.align_low
  have sp := b.sp
  have h0 := H.tmp 0 (by omega)
  cases start <;> apply ex_of_eq
  case false.h => four_run [firstLoad, piece, mulFirstNext, x, m, sp, al]
  case true.h => four_run [firstLoad, piece, mulFirstTailHead, x, m, sp, al]
  case false.ht | true.ht => rfl
  all_goals
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by four_frame [rowClob]⟩, ?_, ?_, ?_⟩
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]; exact H.fourA v he
    · four_out [x, m, sp, win]; exact H.fourN v he
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win]
    · four_out [x, m, sp, win, Bool.false_eq_true] <;> exact h0

theorem tail_load (start : Bool) (v : Valid4 p s) (b : Base p s u) {T Z : Digits} {e o : Nat}
    (H : Held p s u.vg.mem T Z) (he : e+4 ≤ p.k) (x : u.vg.gpr .x1 = ptr p.x e) (m : u.vg.gpr .x3 = ptr p.m e)
    (out : u.vg.gpr .x26 = ptr p.low o) (ho : o+8 ≤ p.k+4) :
    ∃ u', execBlock I (piece (tailLoad start)).1 u =
        some (u', limbs p.low (o+4) ++ limbs p.x e ++ quotTrace p start ++ limbs p.m e) ∧
      Loaded p s e u u' ∧
      u'.vg.gpr .x0 = (if start then u.vg.gpr .x0 + bit u.vg.c else u.vg.gpr .x0) ∧
      win u'.vg = quad (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22) +
        2^256 * (u'.vg.gpr .x0).toNat + val (high T (o+4)) 4 ∧
      u'.vg.gpr .x25 = (if start then T 0 else u.vg.gpr .x25) := by
  have acc := b.access v
  have al := v.align_low
  have sp := b.sp
  have h0 := H.tmp 0 (by omega)
  have four : Four (high T (o+4)) (u.vg.mem.read (ptr p.low (o+4)) 8) (u.vg.mem.read (ptr p.low (o+5)) 8)
      (u.vg.mem.read (ptr p.low (o+6)) 8) (u.vg.mem.read (ptr p.low (o+7)) 8) := H.fourT (by omega)
  have sum := quad_add (u.vg.gpr .x19) (u.vg.gpr .x20) (u.vg.gpr .x21) (u.vg.gpr .x22)
    (u.vg.mem.read (ptr p.low (o+4)) 8) (u.vg.mem.read (ptr p.low (o+5)) 8)
    (u.vg.mem.read (ptr p.low (o+6)) 8) (u.vg.mem.read (ptr p.low (o+7)) 8) false
  rw [four.quad, Bool.toNat_false, Nat.add_zero] at sum
  cases start <;> apply ex_of_eq
  case false.h => four_run [tailLoad, piece, mulTailNext, x, m, sp, al, out]
  case true.h => four_run [tailLoad, piece, mulTailHead, x, m, sp, al, out]
  case false.ht | true.ht => rfl
  all_goals
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by four_frame [rowClob]⟩, ?_, ?_, ?_⟩
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out]; exact H.fourA v he
    · four_out [x, m, sp, win, out]; exact H.fourN v he
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out]
    · four_out [x, m, sp, win, out, Bool.false_eq_true]
    · four_out [x, m, sp, win, out, Bool.false_eq_true]
      rw [Nat.mul_add]
      omega
    · four_out [x, m, sp, win, out, Bool.false_eq_true] <;> exact h0

/-- The exhaustion test. The later rows also fold the pending carry into X0. -/
theorem test_core (fst : Bool) (u : S) :
    ∃ u', execBlock I (piece (testLabel fst)).1 u = some (u', []) ∧
      Frame u u' [] [.x0, .x11] ∧ u'.vg.mem = u.vg.mem ∧ u'.vg.c = u.vg.c ∧
      u'.vg.gpr .x0 = (if fst then u.vg.gpr .x0 else u.vg.gpr .x0 + bit u.vg.c) ∧
      u'.vg.gpr .x11 = (if fst then u.vg.gpr .x27 else u.vg.gpr .x3) - u.vg.gpr .x5 := by
  cases fst <;> apply ex_of_eq
  case false.h => four_run [testLabel, piece, mulTestBreak]
  case true.h => four_run [testLabel, piece, mulTestProceed]
  case false.ht | true.ht => rfl
  all_goals
    refine ⟨by four_frame [reduceCtorEq], ?_, ?_, ?_, ?_⟩
    all_goals four_out [Bool.false_eq_true]

end rind.aarch64.bn
