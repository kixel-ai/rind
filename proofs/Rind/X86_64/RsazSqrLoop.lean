module
public import Rind.X86_64.RsazSqrRedVal
public import Rind.X86_64.RsazSqrReduce
@[expose] public section

/-!
# One iteration of the square's reduction loop, for any bounds

`Loop` is the invariant at the loop's head: the scalar form holds the
reduced value `A` plus the pending digit's multiple of the modulus, and
every input lies within the bound function `b`. `rbody_run` runs the
body (`rbody_bv`); `rbody_step` turns its outputs' values, which the
caller proves from `b` (by evaluation, or by `column31_lt` where interval
bounds overshoot), into the next head's invariant and one `Reduced` step.
-/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

namespace rind.x86_64.rsaz_sqr

/-- What the loop reads but never changes: the modulus copy, the frame and their regions. -/
structure Env (s0 : S) (F N : Addr) (nw : Nat → BitVec 64) : Prop where
  hN : ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s0.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c
  rN : ∀ c, c + 32 ≤ 320 → InRegions (s0.vg.rd ++ s0.vg.wr) (N + BitVec.ofNat 64 c) 32
  rN8 : ∀ c, c + 8 ≤ 320 → InRegions (s0.vg.rd ++ s0.vg.wr) (N + BitVec.ofNat 64 c) 8
  rF : ∀ c, c + 32 ≤ 576 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + BitVec.ofNat 64 c) 32
  rF8 : ∀ c, c + 8 ≤ 576 → InRegions (s0.vg.rd ++ s0.vg.wr) (F + BitVec.ofNat 64 c) 8
  wF : ∀ c, c + 32 ≤ 576 → InRegions s0.vg.wr (F + BitVec.ofNat 64 c) 32
  sFN : Apart32 F N 576 320
  hk : ((s0.vg.gpr .rcx).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0
  z36 : nw 288 = 0
  z37 : nw 296 = 0
  z38 : nw 304 = 0
  z39 : nw 312 = 0

/-- The loop's head: the scalar form holds `A` plus the pending digit's multiple of the modulus. -/
structure Loop (s0 s : S) (F N : Addr) (nw : Nat → BitVec 64) (b : Nat → Nat) (A : Nat) : Prop where
  rsp : s.vg.gpr .rsp = F + 0#64
  r13 : s.vg.gpr .r13 = N + 128#64
  rax : s.vg.gpr .rax = qOf (s.vg.gpr .r10) (s.vg.gpr .rcx)
  gpr : ∀ r, r ∉ [.rax, .rdx, .r9, .r10, .r11, .r12, .r14] → s.vg.gpr r = s0.vg.gpr r
  p12 : ∀ i, i < 4 → lanes s.vg .xmm12 i = lanes s.vg .xmm12 0
  x15 : s.vg.xmm .xmm15 = s0.vg.xmm .xmm15
  h15 : s.vg.ymmHi .xmm15 = s0.vg.ymmHi .xmm15
  bl : ∀ c, c < 32 → (lanes s.vg (vreg (c / 4 + 1)) (c % 4)).toNat ≤ b c
  bp : (lanes s.vg .xmm12 0).toNat ≤ b 32
  b10 : (s.vg.gpr .r10).toNat ≤ b 33
  b11 : (s.vg.gpr .r11).toNat ≤ b 34
  b12 : (s.vg.gpr .r12).toNat ≤ b 35
  bN : ∀ c, c < 40 → (nw (8 * c)).toNat ≤ b (36 + c)
  pd : b 32 < 2 ^ 29
  sf : sform (s.vg.gpr .r10).toNat (s.vg.gpr .r11).toNat (s.vg.gpr .r12).toNat
      (fun c => (lanes s.vg (vreg (c / 4 + 1)) (c % 4)).toNat) (lanes s.vg .xmm12 0).toNat nw =
    A + (lanes s.vg .xmm12 0).toNat * limbs nw 36
  mem : s.vg.mem = s0.vg.mem ∨ ∃ v : BitVec 256, s.vg.mem = s0.vg.mem.writeW (F + 0#64) v
  rd : s.vg.rd = s0.vg.rd
  wr : s.vg.wr = s0.vg.wr
  lo : s.lo = s0.lo

/-- An iteration's outputs in the machine state, indexed as `bodyE`. -/
def outLane (g : VG.X86_64.State) (o : Nat) : BitVec 64 :=
  if o < 32 then lanes g (vreg (o / 4 + 1)) (o % 4)
  else if o < 36 then lanes g .xmm13 (o - 32)
  else if o = 36 then lanes g .xmm9 0
  else if o = 37 then lanes g .xmm12 0
  else if o = 38 then g.gpr .r10
  else if o = 39 then g.gpr .r11
  else if o = 40 then g.gpr .r12
  else g.gpr .rax

/-- The terms an iteration from `s` leaves, with leaf bounds `b`. -/
abbrev bodyAt (s : S) (nw : Nat → BitVec 64) (b : Nat → Nat) : Nat → E :=
  bodyE (lanes s.vg) nw (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .rcx) b

/-- Column (c0 + 3)'s final sum in an iteration from `s`, which `bodyAt` holds as a leaf. -/
abbrev capAt (s : S) (nw : Nat → BitVec 64) (b : Nat → Nat) : E :=
  capE (lanes s.vg) nw (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) (s.vg.gpr .rcx) b

/-- The changes one iteration makes, beyond its outputs. -/
structure Ran (s s' : S) (F N : Addr) (nw : Nat → BitVec 64) (b : Nat → Nat) (c : Nat) : Prop where
  out : ∀ o, o < 42 → outLane s'.vg o = E.bv (bodyAt s nw b o)
  x9 : ∀ i, 1 ≤ i → i < 4 → lanes s'.vg .xmm9 i = 0
  p12 : ∀ i, i < 4 → lanes s'.vg .xmm12 i = lanes s'.vg .xmm12 0
  mem : ∃ v : BitVec 256, s'.vg.mem = s.vg.mem.writeW (F + 0#64) v
  r14 : s'.vg.gpr .r14 = BitVec.ofNat 64 (c - 1)
  zf : s'.vg.zf = some (decide (c = 1))
  gpr : ∀ r, r ∉ [.rax, .rdx, .r9, .r10, .r11, .r12, .r14] → s'.vg.gpr r = s.vg.gpr r
  x15 : s'.vg.xmm .xmm15 = s.vg.xmm .xmm15
  h15 : s'.vg.ymmHi .xmm15 = s.vg.ymmHi .xmm15
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

theorem Loop.readN {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {b : Nat → Nat} {A : Nat}
    (h : Loop s0 s F N nw b A) (e : Env s0 F N nw) :
    ∀ c, c % 8 = 0 → c + 8 ≤ 320 → s.vg.mem.readW (N + BitVec.ofNat 64 c) 64 = nw c := by
  intro c h1 h2
  rcases h.mem with hm | ⟨v, hm⟩
  · rw [hm]; exact e.hN c h1 h2
  · rw [hm, show F + 0#64 = F + BitVec.ofNat 64 0 from rfl, e.sFN.rd _ _ 0 c (by norm_num) (by omega)]
    exact e.hN c h1 h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- One run of the body from the loop's head. -/
theorem rbody_run {s0 s : S} {F N : Addr} {nw : Nat → BitVec 64} {b : Nat → Nat} {A : Nat}
    (h : Loop s0 s F N nw b A) (e : Env s0 F N nw) (c : Nat)
    (hr14 : s.vg.gpr .r14 = BitVec.ofNat 64 c) (hc1 : 1 ≤ c) (hc9 : c ≤ 9) :
    ∃ s', execBlock I Rind.X86_64.RsazSqr.reduceBody s = some (s', bodyTr F N) ∧ Ran s s' F N nw b c := by
  have p (i : Nat) (hi : i < 4) := h.p12 i hi
  obtain ⟨s', hx, hm, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17,
      o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36,
      z1, z2, z3, q0, q1, q2, q3, o38, o39, o40, o41, r14, zf, fr, x15, h15, rd, wr, lo⟩ :=
    rbody_bv s F N (lanes s.vg) nw b h.rsp h.r13 h.rax (xmm_lanes s.vg) (ymmHi_lanes s.vg)
      (p 1 (by decide)) (p 2 (by decide)) (p 3 (by decide)) (h.readN e)
      (by rw [h.rd, h.wr]; exact e.rN) (by rw [h.rd, h.wr]; exact e.rN8)
      (fun c hc => by rw [h.rd, h.wr]; exact e.rF8 c (by omega))
      (fun c hc => by rw [h.wr]; exact e.wF c (by omega))
      (fun x o h1 h2 => e.sFN x o (by omega) h2) c hr14 hc1 hc9
  refine ⟨s', hx, ⟨?_, ?_, ?_, ⟨_, hm⟩, r14, zf, fr, x15, h15, rd, wr, lo⟩⟩
  · intro o ho
    interval_cases o
    all_goals simp only [outLane, lanes, vreg, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
    exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, o36, q0, o38, o39, o40, o41]
  · intro i h1 hi
    interval_cases i <;> simp only [lanes, z1, z2, z3] <;> rfl
  · intro i hi
    interval_cases i <;> simp only [lanes, q0, q1, q2, q3]

theorem sform_congr {a b c p : Nat} {v v' : Nat → Nat} {nw : Nat → BitVec 64} (h : ∀ i, i < 32 → v i = v' i) :
    sform a b c v p nw = sform a b c v' p nw := by
  unfold sform window
  rw [Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])]

set_option maxHeartbeats 4000000 in
/-- The next head's invariant and one `Reduced` step, from the body's outputs' values and bounds. -/
theorem rbody_step {s0 s s' : S} {F N : Addr} {nw : Nat → BitVec 64} {b b' : Nat → Nat} {A c : Nat}
    (h : Loop s0 s F N nw b A) (e : Env s0 F N nw) (r : Ran s s' F N nw b c)
    (hS : (E.bv (capAt s nw b)).toNat = E.nat (capAt s nw b))
    (hn : ∀ o, o < 41 → (outLane s'.vg o).toNat = E.nat (bodyAt s nw b o))
    (hb : ∀ o, o < 32 → (outLane s'.vg o).toNat ≤ b' o)
    (hbp : (outLane s'.vg 37).toNat ≤ b' 32) (hb10 : (outLane s'.vg 38).toNat ≤ b' 33)
    (hb11 : (outLane s'.vg 39).toNat ≤ b' 34) (hb12 : (outLane s'.vg 40).toNat ≤ b' 35)
    (hbN : ∀ c, c < 40 → b (36 + c) ≤ b' (36 + c)) (pd : b' 32 < 2 ^ 29) :
    Loop s0 s' F N nw b' (vform fun o => (outLane s'.vg o).toNat) ∧
      Reduced (limbs nw 36) 4 A (vform fun o => (outLane s'.vg o).toNat) := by
  have hk : ((s.vg.gpr .rcx).toNat * (nw 0).toNat + 1) % 2 ^ 29 = 0 := by
    rw [h.gpr .rcx (by simp)]; exact e.hk
  obtain ⟨⟨D, hD, ha⟩, hs⟩ := rbody_val b (lanes s.vg) nw (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12)
    (s.vg.gpr .rcx) hk e.z36 e.z37 e.z38 hS (fun o => (outLane s'.vg o).toNat) hn
  rw [h.sf] at ha
  have hp := h.bp
  have pd0 := h.pd
  have frame (x : Reg) (hx : x ∉ [.rax, .rdx, .r9, .r10, .r11, .r12, .r14]) : s'.vg.gpr x = s0.vg.gpr x :=
    (r.gpr x hx).trans (h.gpr x hx)
  have o37 : outLane s'.vg 37 = lanes s'.vg .xmm12 0 := by simp [outLane]
  have o38 : outLane s'.vg 38 = s'.vg.gpr .r10 := by simp [outLane]
  have o39 : outLane s'.vg 39 = s'.vg.gpr .r11 := by simp [outLane]
  have o40 : outLane s'.vg 40 = s'.vg.gpr .r12 := by simp [outLane]
  have o41 : outLane s'.vg 41 = s'.vg.gpr .rax := by simp [outLane]
  have win (i : Nat) (hi : i < 32) : outLane s'.vg i = lanes s'.vg (vreg (i / 4 + 1)) (i % 4) := by
    simp [outLane, hi]
  refine ⟨⟨?_, ?_, ?_, ?_, r.p12, r.x15.trans h.x15, r.h15.trans h.h15, ?_, ?_, ?_, ?_, ?_,
    fun i hi => (h.bN i hi).trans (hbN i hi), pd, ?_, ?_, r.rd.trans h.rd, r.wr.trans h.wr, r.lo.trans h.lo⟩,
    (lanes s.vg .xmm12 0).toNat + 2 ^ 29 * D, by omega, ?_⟩
  · rw [frame .rsp (by simp), ← h.gpr .rsp (by simp), h.rsp]
  · rw [frame .r13 (by simp), ← h.gpr .r13 (by simp), h.r13]
  · rw [← o41, ← o38, r.out 41 (by decide), r.out 38 (by decide), frame .rcx (by simp), ← h.gpr .rcx (by simp)]
    rfl
  · exact frame
  · intro i hi; rw [← win i hi]; exact hb i hi
  · rw [← o37]; exact hbp
  · rw [← o38]; exact hb10
  · rw [← o39]; exact hb11
  · rw [← o40]; exact hb12
  · have := hs
    rw [o37, o38, o39, o40] at this
    rw [← this]
    exact sform_congr (fun i hi => by simp only [win i hi])
  · obtain ⟨v', hv'⟩ := r.mem
    rcases h.mem with hm | ⟨v, hm⟩
    · exact Or.inr ⟨v', by rw [hv', hm]⟩
    · exact Or.inr ⟨v', by rw [hv', hm, writeW_writeW]⟩
  · rw [show 29 * 4 = 116 from rfl, ha]
    ring

end rind.x86_64.rsaz_sqr

/-- info: 'rind.x86_64.rsaz_sqr.rbody_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.rbody_step

/-- info: 'rind.x86_64.rsaz_sqr.rbody_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_sqr.rbody_run
