module
public import Rind.Aarch64.BnMont4xRow
public import Rind.Aarch64.BnMontResult
@[expose] public section

/-! Chunks compose into a row and rows into the product. -/

open VG VG.AArch64 Rind.AArch64.BnMulMont rind.aarch64.asm rind.mont
namespace rind.aarch64.bn
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {p : Args} {s u u' : S} {i j r c : Nat} {t T : Digits} {fst : Bool}

theorem Walk.go {l r : Label} {tr : List Leak} (h : execBlock I (piece l).1 u = some (u', tr))
    (e : (piece l).2.next u' = some ([], some r)) : Walk l u r u' tr := by
  have w : Walk l u r u' (tr ++ []) := Walk.one h e
  rwa [List.append_nil] at w

theorem Walk.cast {l r : Label} {tr tr' : List Leak} (h : Walk l u r u' tr) (e : tr = tr') :
    Walk l u r u' tr' := e ▸ h

theorem high_zero (f : Digits) : high f 0 = f := funext fun i => congrArg f (Nat.zero_add i)

theorem eq_exit {l r : Label} {b : Bool} (h : u.vg.zf = b) :
    (Exit.branch (.flags .eq) l r).next u = some ([.branch b], some (if b then l else r)) := by
  subst h; rfl

theorem high_old (old : ∀ j, 4*c+8 ≤ j → j < p.k+4 → T j = t (j-4)) (hc : 4*c+8 ≤ p.k) :
    val (high T (4*c+8)) 4 = val (high t (4*c+4)) 4 :=
  val_congr fun j hj => (old _ (by omega) (by omega)).trans (congrArg t (by omega))

theorem Loaded.tail (L : Loaded p s (4*c+4) u u') (row : Row p s fst r t u) (b : u.vg.gpr .x24 = p.b s r)
    (nib : u.vg.gpr .x28 = bytes 0) (out : u.vg.gpr .x26 = ptr p.low (4*c+4)) (H : Held p s u.vg.mem T (out0 p s))
    (sv : Saved p s T) (old : fst = false → ∀ j, 4*c+4 ≤ j → j < p.k+4 → T j = t (j-4))
    (q : u'.vg.gpr .x25 = T 0) (small : (u'.vg.gpr .x0).toNat ≤ 2)
    (eq : RowEq (p.a s) (p.b s) (p.n s) t T r c 0 (win u'.vg)) : TailInv p s fst r t c 0 u' :=
  ⟨row.frame L.frame, L.x, L.m, L.a, L.n, L.b.trans b, L.nib.trans nib, L.out.trans out, small,
    fun h => absurd h (by decide), T, L.mem ▸ H, sv, q, old, eq⟩

def startTrace (p : Args) : Bool → List Leak
  | true => .branch false :: (limbs p.x 4 ++ quotTrace p true ++ limbs p.m 4)
  | false => limbs p.low 8 ++ limbs p.x 4 ++ quotTrace p true ++ limbs p.m 4

theorem tail_start (v : Valid4 p s) (hk : 8 ≤ p.k) (h : RedInv p s fst r t 4 u) :
    ∃ u', Walk (redEnd fst) u (tailLabel fst) u' (startTrace p fst) ∧ TailInv p s fst r t 0 0 u' := by
  obtain ⟨T, H, sv, old, eq⟩ := h.held
  have small := h.small
  cases fst
  · obtain ⟨u', hx, L, x0, w, q⟩ := tail_load true v h.row.base H (e := 4) (o := 4) (by omega) h.x h.m h.out
      (by omega)
    rw [ite_eq_left rfl] at x0 q
    refine ⟨u', Walk.go (l := .mulTailHead) hx rfl,
      L.tail (c := 0) h.row h.b h.nib h.out H sv (old · · ·) q ?_ (eq.start ?_)⟩
    · rw [x0, add_bit _ _ (by omega)]
      have := Bool.toNat_le u.vg.c
      omega
    · rw [w, x0, ← win_top _ (by omega)]
      exact congrArg _ (high_old (c := 0) (fun j hj hk => old rfl j (by omega) hk) hk)
  · obtain ⟨K, hK⟩ := Nat.dvd_of_mod_eq_zero v.four
    have := v.big
    have rest := h.rest rfl (by decide)
    rw [show p.k-4 = 4*(K-1) by omega] at rest
    have ex := z4_exit (l := .mulShort) (r := .mulFirstTailHead) (by omega : K-1 < 2^56) rest
    rw [decide_eq_false (by omega), ite_eq_right (by omega)] at ex
    obtain ⟨u', hx, L, w, x0, q⟩ := first_load true v h.row.base H (e := 4) (by omega) h.x h.m
    rw [ite_eq_left rfl] at q
    refine ⟨u', Walk.trans (Walk.one (l := .mulTestPost) (t := []) rfl ex) (Walk.go (l := .mulFirstTailHead) hx rfl),
      L.tail (c := 0) h.row h.b h.nib h.out H sv (fun h => absurd h (by decide)) q (by rw [x0]; omega)
        (eq.start ?_)⟩
    rw [w, h.row.zero rfl, show high (fun _ => 0) 4 = (fun _ => 0 : Digits) from rfl, val_zero]
    rfl

def nextTrace (p : Args) (fst : Bool) (c : Nat) : List Leak :=
  .branch false :: ((if fst then [] else limbs p.low (4*c+8+4)) ++ (limbs p.x (4*c+8) ++ limbs p.m (4*c+8)))

theorem tail_next (v : Valid4 p s) (hc : 4*c+12 ≤ p.k) (h : TailInv p s fst r t c 4 u) :
    ∃ u', Walk (testLabel fst) u (tailLabel fst) u' (nextTrace p fst c) ∧ TailInv p s fst r t (c+1) 0 u' := by
  obtain ⟨T, H, sv, hq, old, eq⟩ := h.held
  obtain ⟨a, ha, f, mem, cf, x0, _⟩ := test_core fst u
  obtain ⟨K, hK⟩ := Nat.dvd_of_mod_eq_zero v.four
  have := v.big
  have f' : Frame u a [] rowClob := f.mono (by decide) (by decide)
  have small : (u.vg.gpr .x0).toNat ≤ 1 := h.small
  have row := h.row.frame f'
  have rest := (f.gpr .x10 (by decide)).trans (h.rest (by decide))
  rw [show p.k-(4*c+8) = 4*(K-c-2) by omega] at rest
  have x := (f.gpr .x1 (by decide)).trans h.x
  have m := (f.gpr .x3 (by decide)).trans h.m
  have out := (f.gpr .x26 (by decide)).trans h.out
  have b := (f.gpr .x24 (by decide)).trans h.b
  have nib := (f.gpr .x28 (by decide)).trans h.nib
  have q25 := (f.gpr .x25 (by decide)).trans hq
  have reg (r : Reg) (hr : r ∉ [Reg.x0, .x11]) := f.gpr r hr
  rw [← mem] at H
  cases fst
  · have ex := z4_exit (l := .mulBreak) (r := .mulTailNext) (by omega : K-c-2 < 2^56) rest
    rw [decide_eq_false (by omega), ite_eq_right (by omega)] at ex
    obtain ⟨u', hx, L, y0, w, q⟩ := tail_load false v row.base H (e := 4*c+8) (o := 4*c+8) hc x m out (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at x0 y0 q
    refine ⟨u', ?_, L.tail (c := c+1) row b nib out H sv (fun h j hj => old h j (by omega)) (q.trans q25)
      ?_ (eq.next ?_)⟩
    · exact Walk.cast (Walk.trans (Walk.one (l := .mulTestBreak) ha ex) (Walk.go (l := .mulTailNext) hx rfl))
        (by simp [nextTrace, quotTrace])
    · rw [y0, x0, add_bit _ _ (by omega)]
      have := Bool.toNat_le u.vg.c
      omega
    · rw [w, y0, x0, reg .x19 (by decide), reg .x20 (by decide), reg .x21 (by decide), reg .x22 (by decide),
        ← win_top _ (by omega)]
      exact congrArg _ (high_old (c := c+1) (fun j hj hk => old rfl j (by omega) hk) hc)
  · have ex := z4_exit (l := .mulProceed) (r := .mulFirstNext) (by omega : K-c-2 < 2^56) rest
    rw [decide_eq_false (by omega), ite_eq_right (by omega)] at ex
    obtain ⟨u', hx, L, w, y0, q⟩ := first_load false v row.base H (e := 4*c+8) hc x m
    simp only [Bool.false_eq_true, ↓reduceIte] at x0 q
    refine ⟨u', ?_, L.tail (c := c+1) row b nib out H sv (fun h => absurd h (by decide)) (q.trans q25)
      (by rw [y0, x0]; omega) (eq.next ?_)⟩
    · exact Walk.cast (Walk.trans (Walk.one (l := .mulTestProceed) ha ex) (Walk.go (l := .mulFirstNext) hx rfl))
        (by simp [nextTrace, quotTrace])
    · rw [w, h.row.zero rfl, show high (fun _ => 0) (4*c+8) = (fun _ => 0 : Digits) from rfl, val_zero]
      simp only [win, cf, x0, reg .x19 (by decide), reg .x20 (by decide), reg .x21 (by decide),
        reg .x22 (by decide), Nat.add_zero, ↓reduceIte]

/-! ## Loops -/

def chunkTrace (p : Args) (fst : Bool) (r c : Nat) : List Leak :=
  traces (tailTrace p r c) 0 4 ++ nextTrace p fst c

/-- A row from its first quotient word up to the last chunk's test. -/
def bodyTrace (p : Args) (fst : Bool) (r : Nat) : List Leak :=
  traces (redTrace p r) 0 4 ++ (startTrace p fst ++
    (traces (chunkTrace p fst r) 0 (p.k/4-2) ++ traces (tailTrace p r (p.k/4-2)) 0 4))

theorem red_four (v : Valid4 p s) (hr : r+4 ≤ p.k) (h : RedInv p s fst r t 0 u) :
    ∃ u', Walk (redLabel fst) u (redEnd fst) u' (traces (redTrace p r) 0 4) ∧ RedInv p s fst r t 4 u' :=
  walk_loop (redLabel fst) (redEnd fst) (RedInv p s fst r t) (redTrace p r) 4
    (fun _ _ hi h => red_step v hr hi h) 0 (by decide) h

theorem tail_four (v : Valid4 p s) (hr : r+4 ≤ p.k) (hc : 4*c+8 ≤ p.k) (h : TailInv p s fst r t c 0 u) :
    ∃ u', Walk (tailLabel fst) u (testLabel fst) u' (traces (tailTrace p r c) 0 4) ∧
      TailInv p s fst r t c 4 u' :=
  walk_loop (tailLabel fst) (testLabel fst) (TailInv p s fst r t c) (tailTrace p r c) 4
    (fun _ _ hi h => tail_step v hr hc hi h) 0 (by decide) h

theorem row_body (v : Valid4 p s) (hk : 8 ≤ p.k) (hr : r+4 ≤ p.k) (h : RedInv p s fst r t 0 u) :
    ∃ u', Walk (redLabel fst) u (testLabel fst) u' (bodyTrace p fst r) ∧
      TailInv p s fst r t (p.k/4-2) 4 u' := by
  have h4 := v.four
  obtain ⟨a, ha, ia⟩ := red_four v hr h
  obtain ⟨b, hb, ib⟩ := tail_start v hk ia
  obtain ⟨d, hd, id⟩ := walk_loop (tailLabel fst) (tailLabel fst) (fun c => TailInv p s fst r t c 0)
    (chunkTrace p fst r) (p.k/4-2) (fun c w hc h => by
      obtain ⟨x, hx, ix⟩ := tail_four v hr (by omega) h
      obtain ⟨y, hy, iy⟩ := tail_next v (by omega) ix
      rw [atLoop, ite_self]
      exact ⟨y, hx.trans hy, iy⟩) 0 (Nat.zero_le _) ib
  rw [atLoop, ite_self, Nat.sub_zero] at hd
  obtain ⟨e, he, ie⟩ := tail_four v hr (by omega) id
  exact ⟨e, ha.trans (hb.trans (hd.trans he)), ie⟩

/-! ## The end of a row -/

def put4 (T : Digits) (i : Nat) (a b c d : W) : Digits := upd (upd (upd (upd T i a) (i+1) b) (i+2) c) (i+3) d

theorem put4_four (T : Digits) (i : Nat) (a b c d : W) : Four (high (put4 T i a b c d) i) a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [put4, high, upd]

theorem put4_ne {a b d e : W} (h : j < i ∨ i+4 ≤ j) : put4 T i a b d e j = T j := by
  rw [put4, upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]

theorem Saved.put4 (sv : Saved p s T) (hi : i ≤ p.k) (a b d e : W) : Saved p s (put4 T i a b d e) :=
  fun j hj => (put4_ne (by omega)).trans (sv j hj)

/-- The accumulator after a row. -/
def rowOut (p : Args) (T : Digits) (a b c d top : W) : Digits := upd (high (put4 T p.k a b c d) 4) p.k top

theorem row_result {w : Nat} {a b d e top : W} (hc : 4*c+8 = p.k)
    (res : Result (p.a s) (p.b s) (p.n s) t p.k r) (eq : RowEq (p.a s) (p.b s) (p.n s) t T r c 4 w)
    (h : quad a b d e + 2^256 * top.toNat = w + (t p.k).toNat) :
    Result (p.a s) (p.b s) (p.n s) (rowOut p T a b d e top) p.k (r+4) := by
  have fin := eq.finish (T' := put4 T p.k a b d e) (top := top) (fun j hj => put4_ne (by omega))
    (by rw [hc, ← (put4_four T p.k a b d e).quad]; exact h)
  rw [hc] at fin
  exact res.next4 (by rw [val_four]; exact quad_lt _ _ _ _) fin

theorem rowOut_old {a b d e top : W} (h4 : 4 ≤ j) (hj : j < p.k+4) :
    put4 T p.k a b d e j = rowOut p T a b d e top (j-4) := by
  rw [rowOut, upd_ne (by omega), high, show 4+(j-4) = j by omega]

theorem rowOut_four {a b d e top : W} (hk : 8 ≤ p.k) (hj : j < 4) : rowOut p T a b d e top j = T (4+j) := by
  rw [rowOut, upd_ne (by omega), high, put4_ne (by omega)]

theorem rowOut_top {a b d e top : W} : rowOut p T a b d e top p.k = top := upd_same _ _ _

theorem RedEq.init {a b n t T : Digits} {r w : Nat} (h : w = val t 4) : RedEq a b n t T r 0 w := by
  unfold RedEq
  rw [show val (high b r) 0 = 0 from rfl, show val T 0 = 0 from rfl, h]
  simp

theorem ptr_wrap {a : Addr} (h : a.toNat + 32 < 2^64) :
    carry (ptr a 0) 32#64 false = false ∧ adcV (ptr a 0) 32#64 false = ptr a 4 := by
  rw [ptr_zero]
  constructor
  · exact decide_eq_false (by rw [Bool.toNat_false, show (32#64).toNat = 32 from rfl]; omega)
  · exact BitVec.add_zero _

theorem ptr_rewind0 (a : Addr) (k : Nat) : ptr a k - bytes k = ptr a 0 := by
  rw [ptr_sub a le_rfl, Nat.sub_self]

section
variable {m : Mem} {Z : Digits}
/-- Both halves of a four-word store at the top of the accumulator, with the
reads of the lowest four words between and after them. -/
theorem Held.spill (H : Held p s m T Z) (v : Valid4 p s) (hk : 8 ≤ p.k) (a b d e : W) :
    let m1 := (m.write (ptr p.low p.k) 8 a).write (ptr p.low (p.k+1)) 8 b
    let m2 := (m1.write (ptr p.low (p.k+2)) 8 d).write (ptr p.low (p.k+3)) 8 e
    Held p s m2 (put4 T p.k a b d e) Z ∧
      m1.read (ptr p.low 4) 8 = T 4 ∧ m1.read (ptr p.low 5) 8 = T 5 ∧
      m2.read (ptr p.low 6) 8 = T 6 ∧ m2.read (ptr p.low 7) 8 = T 7 := by
  intro m1 m2
  have H1 := (H.put v (by omega) a (i := p.k)).put v (by omega) b (i := p.k+1)
  have H2 := (H1.put v (by omega) d (i := p.k+2)).put v (by omega) e (i := p.k+3)
  refine ⟨H2, ?_, ?_, (H2.tmp 6 (by omega)).trans (put4_ne (by omega)),
    (H2.tmp 7 (by omega)).trans (put4_ne (by omega))⟩
  · exact (H1.tmp 4 (by omega)).trans ((upd_ne (by omega)).trans (upd_ne (by omega)))
  · exact (H1.tmp 5 (by omega)).trans ((upd_ne (by omega)).trans (upd_ne (by omega)))
end

end rind.aarch64.bn
