module

public import VerifiedGarbage.Proof.Weierstrass.PointFacts
public import VerifiedGarbage.Proof.Fe58.AArch64.P521
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Ecdh.AArch64.Main
public import VerifiedGarbage.Proof.Ecdh.AArch64.MulOk
public import VerifiedGarbage.Proof.Weierstrass.AArch64.TComb

/-! # Code on the second half of the working space (AArch64)

What the scalar multiplications of P-384 and P-521 that run there share:
entering and leaving the code (`near`), and what it keeps. -/

@[expose] public section

namespace VG.Proof.Ecdh.AArch64.Area

open VG VG.AArch64
open VG.Impl.Fe58.AArch64 VG.Proof.Fe58.AArch64
open VG.Impl.Fe58.AArch64.Area (near enter leave)

/-- The registers that the code on the area changes. -/
def nearR : List Reg := tR.filter fun r => ![Reg.x20, .x26, .x27, .x28].contains r

/-- The code on the area `A`, entered with registers `v`, which it keeps in words `w` to `w + 2`. -/
structure SvA (A : Area) (w : Nat) (v : Reg → BitVec 64) (m : M) : Prop where
  x0 : m.g .x0 = A.base
  l1 : m.ln 1 = v .x20
  w26 : m.w w = v .x26
  w27 : m.w (w + 1) = v .x27
  w28 : m.w (w + 2) = v .x28

theorem SvA.kvW {V : List VReg} {A : Area} {w : Nat} {W : Nat → Prop} {v : Reg → BitVec 64} {m m' : M} (h : SvA A w v m)
    (hB : ∀ j, W j → j < w ∨ w + 3 ≤ j) (l : m'.ln 1 = m.ln 1) (k : Kv tR V W m m') : SvA A w v m' :=
  ⟨(k.g _ (by decide)).trans h.x0, l.trans h.l1, (k.w _ fun c => by have := hB _ c; omega).trans h.w26,
    (k.w _ fun c => by have := hB _ c; omega).trans h.w27, (k.w _ fun c => by have := hB _ c; omega).trans h.w28⟩

theorem SvA.kv {V : List VReg} {A : Area} {w B : Nat} {v : Reg → BitVec 64} {m m' : M} (h : SvA A w v m) (hB : B ≤ w) (l : m'.ln 1 = m.ln 1)
    (k : Kv tR V (fun j => j < B) m m') : SvA A w v m' :=
  h.kvW (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) l k

/-- The code on the area of 512 words at `b`. -/
abbrev Sv (b : Addr) : (Reg → BitVec 64) → M → Prop := SvA b 495

theorem Sv.kv {V : List VReg} {b : Addr} {v : Reg → BitVec 64} {m m' : M} (h : Sv b v m) (l : m'.ln 1 = m.ln 1) (k : Kv tR V (fun j => j < 450) m m') : Sv b v m' :=
  SvA.kv h (by decide) l k

theorem ix0A {A : Area} {m : M} (hm : m.g .x0 = A.base) {o : Nat} (i : Nat) (ho : o = 8 * i) (hi : i < A.n) : m.ix A .x0 o = some i :=
  (ix_atN (u := 0) (hm.trans (by simp)) i ho (by omega)).trans (congrArg some (Nat.zero_add _))

theorem ix0 {b : Addr} {m : M} (hm : m.g .x0 = b) (i : Nat) (hi : i < 512) : m.ix b .x0 (8 * i) = some i := ix0A hm i rfl hi

theorem enterA_ok (A : Area) (w : Nat) (hw : w + 2 < A.n) {m : M} (h0 : m.g .x0 + 4096#64 = A.base) :
    T A (.block (enter w)) m fun m' => SvA A w m.g m' ∧ (∀ i < w, m'.w i = m.w i) ∧ (∀ r, r ≠ .x0 → m'.g r = m.g r) ∧ m'.e = m.e ∧
      ∀ r, r ≠ .v30 → m'.v r = m.v r := by
  have hx : m.g .x0 + 2048#64 + 2048#64 = A.base := by rw [← h0, BitVec.add_assoc]; rfl
  let m1 := (m.set .x0 (m.g .x0 + 2048#64)).set .x0 (m.g .x0 + 2048#64 + 2048#64)
  have x1 : m1.g .x0 = A.base := hx
  let m2 := ((m1.put w (m.g .x26)).put (w + 1) (m.g .x27)).put (w + 2) (m.g .x28)
  refine T.cons (m' := m.set .x0 (m.g .x0 + 2048#64)) rfl (T.cons (m' := m1) rfl (T.cons (m' := m1.put w (m.g .x26)) ?_ (T.cons (m' := (m1.put w (m.g .x26)).put (w + 1) (m.g .x27)) ?_ (T.cons (m' := m2) ?_ (T.cons (ins_ex (by decide)) (T.nil ?_))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A x1 w rfl (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := m1.put w _) (o := 8 * w + 8) x1 (w + 1) (by omega) (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := (m1.put w _).put (w + 1) _) (o := 8 * w + 16) x1 (w + 2) (by omega) (by omega)]; rfl
  have l3 : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).ln 1 = m.g .x20 := (ln_set _ (by decide) (by decide) _).trans rfl
  have w3 (i : Nat) : (m2.setV .v30 (setLane (m2.v .v30) 64 1 (m2.g .x20))).w i = if i = w + 2 then m.g .x28 else if i = w + 1 then m.g .x27 else if i = w then m.g .x26 else m.w i := rfl
  exact ⟨⟨hx, l3, by rw [w3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl], by rw [w3, ite_eq_right (by omega), ite_eq_left rfl], by rw [w3, ite_eq_left rfl]⟩,
    fun i hi => by rw [w3, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], fun r hr => (ite_eq_right hr).trans (ite_eq_right hr), rfl,
    fun r hr => ite_eq_right hr⟩

theorem enter_ok {b : Addr} {m : M} (h0 : m.g .x0 + 4096#64 = b) :
    T b (.block enter) m fun m' => Sv b m.g m' ∧ (∀ i < 495, m'.w i = m.w i) ∧ (∀ r, r ≠ .x0 → m'.g r = m.g r) ∧ m'.e = m.e :=
  T.mono (enterA_ok b 495 (show 495 + 2 < 512 by decide) h0) fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

theorem leaveA_ok (A : Area) (w : Nat) (hw : w + 2 < A.n) {v : Reg → BitVec 64} {m : M} (h : SvA A w v m) :
    T A (.block (leave w)) m fun m' => m'.g .x0 + 4096#64 = A.base ∧ (∀ r ∈ [Reg.x20, .x26, .x27, .x28], m'.g r = v r) ∧ (∀ r ∉ [Reg.x0, .x20, .x26, .x27, .x28], m'.g r = m.g r) ∧ m'.w = m.w ∧ m'.v = m.v := by
  have x4 := h.x0
  let a1 := m.set .x20 (m.ln 1)
  let a2 := a1.set .x26 (m.w w)
  let a3 := a2.set .x27 (m.w (w + 1))
  let a4 := a3.set .x28 (m.w (w + 2))
  refine T.cons (m' := a1) rfl (T.cons (m' := a2) ?_ (T.cons (m' := a3) ?_ (T.cons (m' := a4) ?_ (T.cons (m' := a4.set .x0 (A.base - 2048#64)) ?_ (T.cons (m' := (a4.set .x0 (A.base - 2048#64)).set .x0 (A.base - 2048#64 - 2048#64)) rfl (T.nil ⟨?_, fun r hr => ?_, fun r hr => ?_, rfl, rfl⟩))))))
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := a1) x4 w rfl (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := a2) (o := 8 * w + 8) x4 (w + 1) (by omega) (by omega)]; rfl
  · simp only [VG.Proof.Fe58.AArch64.ex, ix0A (m := a3) (o := 8 * w + 16) x4 (w + 2) (by omega) (by omega)]; rfl
  · rw [← show a4.g .x0 = A.base from x4]; rfl
  · show A.base - 2048#64 - 2048#64 + 4096#64 = A.base
    grind
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h.l1
    · exact h.w26
    · exact h.w27
    · exact h.w28
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [M.set, hr, ite_false, a4, a3, a2, a1]

theorem leave_ok {b : Addr} {v : Reg → BitVec 64} {m : M} (h : Sv b v m) :
    T b (.block leave) m fun m' => m'.g .x0 + 4096#64 = b ∧ (∀ r ∈ [Reg.x20, .x26, .x27, .x28], m'.g r = v r) ∧ (∀ r ∉ [Reg.x0, .x20, .x26, .x27, .x28], m'.g r = m.g r) ∧ m'.w = m.w :=
  T.mono (leaveA_ok b 495 (show 495 + 2 < 512 by decide) h) fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

theorem nearA_okW {V : List VReg} (A : Area) (w : Nat) (hw : w + 2 < A.n) {W : Nat → Prop} (hB : ∀ j, W j → j < w ∨ w + 3 ≤ j) {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = A.base)
    (h : ∀ m1 : M, m1.g .x0 = A.base → (∀ i < w, m1.w i = m.w i) → m1.e = m.e → T A c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V W m1 m2) :
    T A (near c w) m fun m' => (∃ m2, Q m2 ∧ ∀ i < w, m'.w i = m2.w i) ∧ (∀ r ∉ nearR, m'.g r = m.g r) ∧ ∀ r, r ∉ V → r ≠ .v30 → m'.v r = m.v r := by
  refine T.seq (T.mono (enterA_ok A w hw h0) fun m3 ⟨v3, w3, g3, e3, u3⟩ => T.seq (T.mono (h m3 v3.x0 w3 e3) fun m4 ⟨q4, l4, k4⟩ =>
    T.mono (leaveA_ok A w hw (v3.kvW hB l4 k4)) fun m5 ⟨x5, r5, g5, w5, v5⟩ => ⟨⟨m4, q4, fun _ _ => by rw [w5]⟩, fun r hr => ?_,
      fun r hv h30 => by rw [v5, k4.v r hv]; exact u3 r h30⟩))
  by_cases r0 : r = .x0
  · subst r0
    have := x5.trans h0.symm
    grind
  by_cases r1 : r ∈ [Reg.x20, .x26, .x27, .x28]
  · exact r5 r r1
  · exact (g5 r fun h => (List.mem_cons.mp h).elim r0 r1).trans ((k4.g r fun hm => hr (List.mem_filter.mpr ⟨hm, by simpa using r1⟩)).trans (g3 r r0))

theorem nearA_ok {V : List VReg} (A : Area) (w : Nat) (hw : w + 2 < A.n) {B : Nat} (hB : B ≤ w) {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = A.base)
    (h : ∀ m1 : M, m1.g .x0 = A.base → (∀ i < w, m1.w i = m.w i) → m1.e = m.e → T A c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V (fun j => j < B) m1 m2) :
    T A (near c w) m fun m' => (∃ m2, Q m2 ∧ ∀ i < w, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r :=
  T.mono (nearA_okW A w hw (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) h0 h) fun _ ⟨a, b, _⟩ => ⟨a, b⟩

theorem near_ok {V : List VReg} {b : Addr} {Q : M → Prop} {c : Prog isa} {m : M} (h0 : m.g .x0 + 4096#64 = b)
    (h : ∀ m1 : M, m1.g .x0 = b → (∀ i < 495, m1.w i = m.w i) → m1.e = m.e → T b c m1 fun m2 => Q m2 ∧ m2.ln 1 = m1.ln 1 ∧ Kv tR V (fun j => j < 450) m1 m2) :
    T b (near c) m fun m' => (∃ m2, Q m2 ∧ ∀ i < 495, m'.w i = m2.w i) ∧ ∀ r ∉ nearR, m'.g r = m.g r :=
  nearA_ok b 495 (show 495 + 2 < 512 by decide) (Nat.le_of_lt (by decide)) h0 h

/-! ## The state -/

open VG.Impl.Mont VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Fe58.AArch64.Area
open VG.Proof.Mont VG.Proof.Mont.AArch64 VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 VG.Proof.Ecdsa.AArch64
open VG.Spec.Weierstrass
open VG.Impl.Ecdh.AArch64 (PX PY)

/-- What the multiplication writes. -/
def mulW (c : Cfg) : List (Nat × Nat) := (4096, 4096) :: slW c [RX, RY, RZ] ++ chainWc c

/-- What a multiplication on an area of `N` words writes. -/
def mulWN (c : Cfg) (N : Nat) : List (Nat × Nat) := (4096, 8 * N) :: slW c [RX, RY, RZ] ++ chainWc c

/-- What each part of a multiplication that writes `W` keeps. -/
structure Part (W : List (Nat × Nat)) (base : Addr) (s t : State) : Prop where
  gpr : ∀ r ∉ tcombClob 9, t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  mem : Unch base W s.mem t.mem

theorem Part.trans {W : List (Nat × Nat)} {base : Addr} {s t u : State} (h : Part W base s t) (k : Part W base t u) : Part W base s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp, (h.mem.trans k.mem).mono fun _ hw => (List.mem_append.mp hw).elim id id⟩

theorem Part.mono {W W' : List (Nat × Nat)} {base : Addr} {s t : State} (h : Part W base s t) (hW : ∀ w ∈ W, w ∈ W') : Part W' base s t :=
  ⟨h.gpr, h.rd, h.wr, h.sp, h.mem.mono hW⟩

theorem Part.scr {W : List (Nat × Nat)} {base : Addr} {s t : State} (h : Part W base s t) (hs : Scr s base size) : Scr t base size :=
  ⟨(h.gpr _ (by decide)).trans hs.x0, by rw [h.wr]; exact hs.wr, hs.nowrap, hs.enc⟩

theorem off_at (base : Addr) (d : Nat) : off (base + 4096#64) d = off base (4096 + d) := by
  show base + 4096#64 + BitVec.ofNat 64 d = base + BitVec.ofNat 64 (4096 + d)
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem look_wA (base : Addr) (s : State) {A : Area} (hA : A.base = base + 4096#64) {i : Nat} (hi : i < A.n) : (look A s).w i = word s.mem base (4096 + 8 * i) :=
  (look_wN hi).trans (by rw [hA, word, off_at])

theorem look_w (base : Addr) (s : State) {i : Nat} (hi : i < 512) : (look (base + 4096#64) s).w i = word s.mem base (4096 + 8 * i) :=
  look_wA base s (A := base + 4096#64) rfl hi

theorem sub_sub (x y z : BitVec 64) : x - (y + z) = x - y - z := by grind

/-- The area is writable. -/
theorem ar_atA {base : Addr} {s : State} {A : Area} (hA : A.base = base + 4096#64) (hs : Scr s base (4096 + 8 * A.n)) : Ar A s := by
  have hn := hs.nowrap
  have := A.le
  have hb : A.base.toNat = base.toNat + 4096 := by
    rw [hA]
    show (base.toNat + 4096) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨fun d n hd hn' => ⟨_, hs.wr, by rw [hA, off_at]; exact hs.contains (by omega) hn'⟩, by omega⟩

theorem ar_at {base : Addr} {s : State} (hs : Scr s base size) : Ar (base + 4096#64) s := ar_atA (A := base + 4096#64) rfl hs

theorem fr_memA {base : Addr} {s t : State} {A : Area} (hA : A.base = base + 4096#64) (f : Fr A s t) : Unch base [(4096, 8 * A.n)] s.mem t.mem := by
  refine fun x hx => f.memN x fun w hw => ?_
  rw [List.mem_singleton.mp hw]
  have h1 := hx _ (List.mem_cons_self ..)
  have := A.hi
  simp only [ofs] at h1 ⊢
  rw [hA, sub_sub]
  generalize x - base = y at *
  generalize A.n = N at *
  bv_omega

theorem fr_mem {base : Addr} {s t : State} (f : Fr (base + 4096#64) s t) : Unch base [(4096, 4096)] s.mem t.mem := fr_memA (A := base + 4096#64) rfl f

theorem clob9 : ∀ r ∈ nearR, r ∈ tcombClob 9 := by decide +kernel

theorem near_stAW {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} (hs : Scr s base size) {A : Area} (hA : A.base = base + 4096#64) (hz : Scr s base (4096 + 8 * A.n))
    {w : Nat} (hw : w + 2 < A.n) {B : Nat → Prop} (hB : ∀ j, B j → j < w ∨ w + 3 ≤ j) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = A.base → (∀ i < w, m.w i = (look A s).w i) → m.e = (look A s).e → T A q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V B m m') (hW : (4096, 8 * A.n) ∈ W) :
    WP isa (near q w) s fun t => ((∃ m, Q m ∧ ∀ i < w, (look A t).w i = m.w i) ∧ Part W base s t) ∧ ∀ r, r ∉ V → r ≠ .v30 → t.v r = s.v r := by
  refine WP.mono (nearA_okW (m := look A s) A w hw hB ((congrArg (· + 4096#64) hs.x0).trans hA.symm) h s (ar_atA hA hz) rfl) fun t ⟨⟨q, g, u⟩, f⟩ =>
    ⟨⟨q, ⟨fun r hr => g r fun h => hr (clob9 r h), f.rd, f.wr, f.sp, (fr_memA hA f).mono fun _ hw' => List.mem_singleton.mp hw' ▸ hW⟩⟩, u⟩

theorem near_stA {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} (hs : Scr s base size) {A : Area} (hA : A.base = base + 4096#64) (hz : Scr s base (4096 + 8 * A.n))
    {w : Nat} (hw : w + 2 < A.n) {B : Nat} (hB : B ≤ w) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = A.base → (∀ i < w, m.w i = (look A s).w i) → m.e = (look A s).e → T A q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V (fun j => j < B) m m') (hW : (4096, 8 * A.n) ∈ W) :
    WP isa (near q w) s fun t => (∃ m, Q m ∧ ∀ i < w, (look A t).w i = m.w i) ∧ Part W base s t :=
  WP.mono (near_stAW hs hA hz hw (fun _ c => .inl (Nat.lt_of_lt_of_le c hB)) h hW) fun _ h => h.1

theorem near_st {W : List (Nat × Nat)} {V : List VReg} {base : Addr} {s : State} (hs : Scr s base size) {q : Prog isa} {Q : M → Prop}
    (h : ∀ m : M, m.g .x0 = base + 4096#64 → (∀ i < 495, m.w i = (look (base + 4096#64) s).w i) → m.e = (look (base + 4096#64) s).e → T (base + 4096#64) q m fun m' => Q m' ∧ m'.ln 1 = m.ln 1 ∧ Kv tR V (fun j => j < 450) m m') (hW : (4096, 4096) ∈ W := by simp [mulW]) :
    WP isa (near q) s fun t => (∃ m, Q m ∧ ∀ i < 495, (look (base + 4096#64) t).w i = m.w i) ∧ Part W base s t :=
  near_stA hs (A := base + 4096#64) rfl hs (show 495 + 2 < 512 by decide) (Nat.le_of_lt (by decide)) h hW

/-- A point from the code's `X` and `Z²`. -/
theorem rep_x {C : Curve} (hC : Law C) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) (hQ : Q ≠ .infinity) : ∃ y, Rep C X y (Z * Z) Q := by
  rcases h with h | h
  · exact absurd h.1 hQ
  cases Q with
  | infinity => exact absurd rfl hQ
  | affine x y =>
    obtain ⟨h1, h2, h3⟩ := h
    have hz : Z ≠ 0 := fun h => h1 (by rw [h]; grind)
    refine ⟨y * (Z * Z), hC.mul_ne_zero hz hz, ?_, rfl⟩
    have h4 : (X - x * (Z * Z)) * Z = 0 := by grind
    by_cases h5 : X - x * (Z * Z) = 0
    · grind
    · exact absurd h4 (hC.mul_ne_zero h5 hz)

theorem rep_neg {C : Curve} {X y Z : Fe C} {Q : Point C} (h : Rep C X y Z (negPt Q)) : ∃ y, Rep C X y Z Q := by
  cases Q with
  | infinity => exact ⟨y, h⟩
  | affine a b => exact ⟨b * Z, h.1, h.2.1, rfl⟩

/-! ## Parts of a multiplication -/

theorem Part.of {W' : List (Nat × Nat)} {base : Addr} {rs : List Reg} {W : List (Nat × Nat)} {s t : State} (g : ∀ r, r ∉ rs → t.gpr r = s.gpr r) (hr : ∀ r ∈ rs, r ∈ tcombClob 9)
    (rd : t.rd = s.rd) (wr : t.wr = s.wr) (sp : t.sp = s.sp) (u : Unch base W s.mem t.mem) (hW : ∀ w ∈ W, ∃ w' ∈ W', w'.1 ≤ w.1 ∧ w.1 + w.2 ≤ w'.1 + w'.2) : Part W' base s t :=
  ⟨fun r h => g r fun h' => h (hr r h'), rd, wr, sp, u.cover hW⟩

theorem sl9 {c : Cfg} (h9 : c.n ≤ 9) {i : Nat} (hi : i < 45) (ht : i ≠ TMP) : c.sl i + 8 * c.n ≤ 4024 ∧ c.sl i + 72 ≤ 4024 := by
  have h := Nat.mul_le_mul h9 (Nat.le_of_lt_succ hi)
  rw [sl_eq c i ht, Nat.mul_assoc]
  omega

theorem mulW_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    ∀ w ∈ mulW c, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by have := sl9 h9 hi hl.2.2.2.2; show _ ≤ 4096; omega)
  · exact apart_slW (i := i) (l := [RX, RY, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem mulWN_apart {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {N i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    ∀ w ∈ mulWN c N, c.sl i + 8 * c.n ≤ w.1 ∨ w.1 + w.2 ≤ c.sl i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hl
  refine apart_append (fun w hw => ?_) (apart_chainWc hc.toBaseCfgOk hi (by simp [hl]))
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl (by have := sl9 h9 hi hl.2.2.2.2; show _ ≤ 4096; omega)
  · exact apart_slW (i := i) (l := [RX, RY, RZ]) (by simp [hl]) (by omega) (by decide) w hw

theorem Part.svN {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {N : Nat} {base : Addr} {s t : State} (h : Part (mulWN c N) base s t) (hs : Scr s base size) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulWN_apart hc h9 hi hl)

theorem Part.sv {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) {base : Addr} {s t : State} (h : Part (mulW c) base s t) (hs : Scr s base size) {i : Nat} (hi : i < 45) (hl : i ∉ [RX, RY, RZ, ACC, TMP]) :
    sv c base t i = sv c base s i := sv_unch h.mem hc.n10 hs.nowrap hi (mulW_apart hc h9 hi hl)

/-- The area's words that a part keeps. -/
theorem look_keepA {base : Addr} {W : List (Nat × Nat)} {s t : State} {A : Area} (hA : A.base = base + 4096#64) (u : Unch base W s.mem t.mem) {i : Nat} (hi : i < A.n)
    (hW : ∀ w ∈ W, 4096 + 8 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 4096 + 8 * i) : (look A t).w i = (look A s).w i := by
  have := A.hi
  rw [look_wA _ _ hA hi, look_wA _ _ hA hi]; exact u.word hW (by omega)

theorem look_keep {base : Addr} {W : List (Nat × Nat)} {s t : State} (u : Unch base W s.mem t.mem) {i : Nat} (hi : i < 512) (hW : ∀ w ∈ W, 4096 + 8 * i + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 4096 + 8 * i) :
    (look (base + 4096#64) t).w i = (look (base + 4096#64) s).w i :=
  look_keepA (A := base + 4096#64) rfl u hi hW

theorem mulWN_fixed {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) (N : Nat) : FixedOk c (mulWN c N) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (Nat.le_trans (Nat.le_of_add_right_le (sl9 h9 (by decide) (by decide)).2) (show 4024 ≤ 4096 by decide))
  · exact ((fixedOk_slW (l := [RX, RY, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

theorem mulW_fixed {c : Cfg} (hc : CfgOk c) (h9 : c.n ≤ 9) : FixedOk c (mulW c) := fun w hw => by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inr (Nat.le_trans (Nat.le_of_add_right_le (sl9 h9 (by decide) (by decide)).2) (by decide))
  · exact ((fixedOk_slW (l := [RX, RY, RZ]) (by decide)).append (fixedOk_chainWc hc.toBaseCfgOk)) w hw

end VG.Proof.Ecdh.AArch64.Area
