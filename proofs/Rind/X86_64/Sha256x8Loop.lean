module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Sha256x8Round
public import Rind.X86_64.Sha256x8Layout
@[expose] public section

/-!
# The 64 rounds of `sha256x8::compress`

The block runs the rounds eight a pass, RCX and R9 a pass further on the
schedule and the constants each time: six passes that also expand the
schedule, then two that only consume it. Before round `r` of pass `P`,
the working variables of round `8P + r` are in the registers `reg r`, the
schedule's words up to the sixteenth after that round's are in the stack
buffer, the chaining values after them, and memory outside the buffer is as
the setup left it (`Inv`). `round_stepE` and `round_stepC` run a round's
code on terms (`expand_ok`, `consume_ok`) to keep it.
-/

open VG VG.X86_64 Rind.X86_64.Sha256x8 rind.spec rind.sha256_rounds rind.x86_64.asm rind.x86_64.block

namespace rind.x86_64.sha256x8

/-! ## Eight elements, without terms -/

/-- A YMM register holds the eight elements `f 0` to `f 7`. -/
def Holds8 (g : VG.X86_64.State) (r : XReg) (f : Nat → BitVec 32) : Prop :=
  g.xmm r = ofDwords (f 0) (f 1) (f 2) (f 3) ∧ g.ymmHi r = ofDwords (f 4) (f 5) (f 6) (f 7)

/-- The 256 bits that hold the eight elements `f 0` to `f 7`. -/
def pack8 (f : Nat → BitVec 32) : BitVec 256 :=
  ofDwords (f 4) (f 5) (f 6) (f 7) ++ ofDwords (f 0) (f 1) (f 2) (f 3)

theorem holds_of {g : VG.X86_64.State} {r : XReg} {E : V → BitVec 32} {f : Nat → T} :
    Holds g r E (Y.of f) ↔ Holds8 g r fun l => (f l).eval E := Iff.rfl

theorem pack_of (E : V → BitVec 32) (f : Nat → T) : pack E (Y.of f) = pack8 fun l => (f l).eval E := rfl

theorem pack_fresh (E : V → BitVec 32) (b : Reg) (j : Nat) :
    pack E (fresh b j) = pack8 fun l => E (.mem b j l) := rfl

theorem pack8_congr {f g : Nat → BitVec 32} (h : ∀ l < 8, f l = g l) : pack8 f = pack8 g := by
  simp only [pack8, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem holds8_congr {g : VG.X86_64.State} {r : XReg} {f f' : Nat → BitVec 32} (h : Holds8 g r f)
    (e : ∀ l < 8, f l = f' l) : Holds8 g r f' := by
  simp only [Holds8, ← e 0 (by decide), ← e 1 (by decide), ← e 2 (by decide), ← e 3 (by decide),
    ← e 4 (by decide), ← e 5 (by decide), ← e 6 (by decide), ← e 7 (by decide)]
  exact h

/-! ## FIPS 180-4, lane by lane -/

/-- Lane `l`'s schedule, from its block's words `M l`. -/
def Wl (M : Nat → List (BitVec 32)) (l : Nat) : List (BitVec 32) := sha256.schedule (M l)

/-- Lane `l`'s working variables after `i` rounds from its chaining value `H l`. -/
def St (H M : Nat → List (BitVec 32)) (l i : Nat) : List (BitVec 32) :=
  (List.range i).foldl (sha256Round (Wl M l)) (H l)

theorem St_succ (H M : Nat → List (BitVec 32)) (l i : Nat) :
    St H M l (i + 1) = sha256Round (Wl M l) (St H M l i) i := by
  simp only [St, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## Scalar steps -/

theorem Scal.holds8 {s t : S} (h : Scal s t) {r : XReg} {f : Nat → BitVec 32} (hr : Holds8 s.vg r f) :
    Holds8 t.vg r f := by
  unfold Holds8 at *; rw [h.vg]; exact hr

theorem exec_add_imm (s : S) (d : Reg) (v : BitVec 32) :
    ∃ t, Rind.X86_64.exec (.vg (.alu .add d (.imm v))) s = some t ∧ Scal s t ∧
      t.vg.gpr d = s.vg.gpr d + v.signExtend 64 ∧ ∀ g, g ≠ d → t.vg.gpr g = s.vg.gpr g :=
  ⟨_, rfl, ⟨rfl, rfl, rfl⟩, by simp [State.setReg], fun g hg => by simp [State.setReg, hg]⟩

theorem exec_sub_one (s : S) :
    ∃ t, Rind.X86_64.exec (.vg (.alu32 .sub .rax (.imm 1))) s = some t ∧ Scal s t ∧
      t.vg.gpr .rax = ((s.vg.gpr .rax).setWidth 32 - 1#32).setWidth 64 ∧
      t.vg.zf = some (((s.vg.gpr .rax).setWidth 32 - 1#32) == 0) ∧ ∀ g, g ≠ .rax → t.vg.gpr g = s.vg.gpr g :=
  ⟨_, rfl, ⟨rfl, rfl, rfl⟩, by simp [State.setReg32, State.setReg],
    by simp [State.setReg32, State.setReg, arithFlags, State.setFlags],
    fun g hg => by simp [State.setReg32, State.setReg, hg]⟩

theorem count_down (c : Nat) (h1 : 1 ≤ c) (h8 : c ≤ 8) :
    ((BitVec.ofNat 64 c).setWidth 32 - 1#32).setWidth 64 = BitVec.ofNat 64 (c - 1) ∧
      (((BitVec.ofNat 64 c).setWidth 32 - 1#32) == 0) = decide (c = 1) := by
  interval_cases c <;> decide

/-- A run's facts about a slot no store of the run reached. -/
theorem Rel.read {p : Plan} {E : V → BitVec 32} {s₀ s : S} {a : Abs} (h : Rel p E s₀ a s) {addr : Addr}
    (hd : ∀ k, (a.out k).isSome → (⟨addr, 32⟩ : Region).Disjoint (slotR s₀ p.wb k)) :
    s.vg.mem.readW addr 256 = s₀.vg.mem.readW addr 256 := by
  unfold Mem.readW
  congr 1
  exact rind.asm.read_in (r := ⟨addr, 32⟩) (by simp [Region.Contains]) fun x hx =>
    h.mem x fun k hk => hd k hk x hx

/-! ## The layout -/

/-- `and rsp, -32`. -/
def aligned (e : S) : Addr := e.vg.gpr .rsp &&& (0xffffffe0#32).signExtend 64
/-- The buffer `sub rsp, 2304` reserves: the schedule, then the chaining values. -/
def tBase (e : S) : Addr := aligned e - 2304
def bufT (e : S) : Region := ⟨tBase e, 2304⟩

/-- What the setup's scalar part leaves for the rest, `s₁` being the state
after it: the buffers, writable or readable and apart, and the table. -/
structure Layout (e s₁ : S) : Prop where
  tIn : InRegions s₁.vg.wr (tBase e) 2304
  dIn : InRegions s₁.vg.wr (e.vg.gpr .rdi) 256
  bIn : InRegions s₁.vg.rd (e.vg.gpr .rsi) 512
  kIn : InRegions s₁.vg.rd (e.vg.gpr .rdx) 2080
  td : (bufT e).Disjoint (bufD e)
  tb : (bufT e).Disjoint (bufB e)
  tk : (bufT e).Disjoint (bufK e)
  krow : ∀ t < 64, s₁.vg.mem.readW (e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 32 * t)) 256 =
    pack8 fun _ => sha256.K[t]!

theorem slotT_sub (e : S) {j : Nat} (hj : j < 72) :
    Region.Sub ⟨tBase e + BitVec.ofNat 64 (32 * j), 32⟩ (bufT e) := sub_offset (by omega)

theorem slotK_sub (e : S) {t : Nat} (ht : t < 64) :
    Region.Sub ⟨e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 32 * t), 32⟩ (bufK e) := sub_offset (by omega)

/-! ## The rounds' invariant -/

/-- Before round `r` of pass `P`, the counter in RAX started at `cnt`: the
working variables of round `8P + r` in `reg r`, the schedule up to the
sixteenth word after that round's, the chaining values, and the rest as
`s₁` left it. -/
structure Inv (e s₁ : S) (H M : Nat → List (BitVec 32)) (cnt P r : Nat) (s : S) : Prop where
  gpr : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r9 → s.vg.gpr g = s₁.vg.gpr g
  rest : restOf s = restOf s₁
  rcx : s.vg.gpr .rcx = tBase e + BitVec.ofNat 64 (256 * P)
  r9 : s.vg.gpr .r9 = e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 256 * P)
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (cnt - P)
  regs : ∀ p < 8, Holds8 s.vg (reg r p) fun l => (St H M l (8 * P + r))[p]!
  sched : ∀ j < 64, j < 16 + 8 * P + r →
    s.vg.mem.readW (tBase e + BitVec.ofNat 64 (32 * j)) 256 = pack8 fun l => (Wl M l)[j]!
  init : ∀ i < 8, s.vg.mem.readW (tBase e + BitVec.ofNat 64 (32 * (64 + i))) 256 = pack8 fun l => (H l)[i]!
  mem : ∀ x, ¬ (bufT e).Contains x 1 → s.vg.mem x = s₁.vg.mem x

variable {e s₁ : S} {H M : Nat → List (BitVec 32)} {cnt : Nat}

theorem Inv.rd {P r : Nat} {s : S} (h : Inv e s₁ H M cnt P r s) : s.vg.rd = s₁.vg.rd := congrArg (·.1) h.rest
theorem Inv.wr {P r : Nat} {s : S} (h : Inv e s₁ H M cnt P r s) : s.vg.wr = s₁.vg.wr :=
  congrArg (·.2.1) h.rest

theorem Inv.rcx_slot {P r : Nat} {s : S} (h : Inv e s₁ H M cnt P r s) (j : Nat) :
    at_ s .rcx j = tBase e + BitVec.ofNat 64 (32 * (8 * P + j)) := by
  rw [at_, h.rcx, add_ofNat]; congr 2; omega

theorem Inv.r9_slot {P r : Nat} {s : S} (h : Inv e s₁ H M cnt P r s) (j : Nat) :
    at_ s .r9 j = e.vg.gpr .rdx + BitVec.ofNat 64 (32 + 32 * (8 * P + j)) := by
  rw [at_, h.r9, add_ofNat]; congr 2; omega

/-- A slot outside the stack buffer reads as `s₁`'s. -/
theorem Inv.read_out {P r : Nat} {s : S} (h : Inv e s₁ H M cnt P r s) {a : Addr}
    (hr : (⟨a, 32⟩ : Region).Disjoint (bufT e)) : s.vg.mem.readW a 256 = s₁.vg.mem.readW a 256 := by
  unfold Mem.readW
  congr 1
  exact rind.asm.read_in (r := ⟨a, 32⟩) (by simp [Region.Contains]) fun x hx => h.mem x (hr x hx)

/-- Round `o + r`'s values: the working variables `Inv` gives. -/
abbrev envAt (H M : Nat → List (BitVec 32)) (P r : Nat) : V → BitVec 32 :=
  roundE (fun l => St H M l (8 * P + r)) (Wl M) (8 * P)

theorem Inv.start {P r : Nat} {s : S} {p : Plan} (h : Inv e s₁ H M cnt P r s) :
    Rel p (envAt H M P r) s (start r) s := by
  refine ⟨Same.refl s, fun _ _ => rfl, fun q y hy => ?_, fun _ _ hy => by cases hy⟩
  obtain ⟨p, hp, rfl, rfl⟩ := regsOf_some (f := fun p => Y.of (wv p)) hy
  exact h.regs p hp

/-- Round `r` of pass `P` sees the schedule and the constants at RCX and R9. -/
theorem Inv.val {P r : Nat} {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M cnt P r s) {b : Reg} {j : Nat}
    (hb : b = .rcx ∧ 8 * P + j < 64 ∧ j < 16 + r ∨ b = .r9 ∧ j < 8) (hP : P < 8) :
    s.vg.mem.readW (at_ s b j) 256 = pack (envAt H M P r) (fresh b j) := by
  rw [pack_fresh]
  rcases hb with ⟨rfl, hj, hj'⟩ | ⟨rfl, hj⟩
  · rw [h.rcx_slot, h.sched _ hj (by omega)]
    rfl
  · rw [h.r9_slot, h.read_out ((hl.tk.symm.sub_left (slotK_sub e (by omega))) ), hl.krow _ (by omega)]
    rfl

theorem Inv.rdT {P r : Nat} {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M cnt P r s) {j : Nat}
    (hj : 8 * P + j < 72) : InRegions s.vg.wr (at_ s .rcx j) 32 := by
  rw [h.wr, h.rcx_slot]; exact inRegions_sub hl.tIn (by omega)

theorem Inv.rdK {P r : Nat} {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M cnt P r s) {j : Nat}
    (hj : 8 * P + j < 64) : InRegions s.vg.rd (at_ s .r9 j) 32 := by
  rw [h.rd, h.r9_slot]; exact inRegions_sub hl.kIn (by omega)

/-! ## A round -/

theorem ctxE {P r : Nat} {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M cnt P r s) (hP : P < 6) (hr : r < 8) :
    Ctx (planE r) (envAt H M P r) s := by
  refine ⟨fun b j hok => ?_, fun b j hok => ?_, fun b j k hok hb hw => ?_, fun k hw => ?_, fun hok => ?_⟩
  · simp only [planE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact inRegions_right (h.rdT hl (by omega))
    · exact inRegions_left (h.rdK hl (by omega))
  · simp only [planE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact h.val hl (.inl ⟨rfl, by omega, hj⟩) (by omega)
    · exact h.val hl (.inr ⟨rfl, hj⟩) (by omega)
  · simp only [planE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok hw
    rcases hok with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact absurd rfl hb
    · subst hw
      simp only [slotR, planE]
      rw [h.r9_slot, h.rcx_slot]
      exact (hl.tk.symm.sub_left (slotK_sub e (by omega))).sub_right (slotT_sub e (by omega))
  · simp only [planE, beq_iff_eq] at hw
    subst hw
    exact h.rdT hl (by omega)
  · simp [planE] at hok

theorem ctxC {P r : Nat} {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M cnt P r s) (hP : P < 8) :
    Ctx planC (envAt H M P r) s := by
  refine ⟨fun b j hok => ?_, fun b j hok => ?_, fun b j k hok hb hw => ?_, fun k hw => ?_, fun hok => ?_⟩
  · simp only [planC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact inRegions_right (h.rdT hl (by omega))
    · exact inRegions_left (h.rdK hl (by omega))
  · simp only [planC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact h.val hl (.inl ⟨rfl, by omega, by omega⟩) hP
    · exact h.val hl (.inr ⟨rfl, hj⟩) hP
  · simp [planC] at hw
  · simp [planC] at hw
  · simp [planC] at hok

theorem arun_ok {p : Plan} {r : Nat} {sch : Bool} {is : List Rind.X86_64.Instr}
    (h : (arun p (start r) is).map (done r sch) = some true) :
    ∃ a, arun p (start r) is = some a ∧ done r sch a = true := by
  cases e' : arun p (start r) is with
  | none => rw [e'] at h; cases h
  | some a => rw [e'] at h; exact ⟨a, rfl, Option.some.inj h⟩

theorem regs_next {P r : Nat} {p : Plan} {s s' : S} {a : Abs} {sch : Bool}
    (hrel : Rel p (envAt H M P r) s a s') (hd : done r sch a = true) :
    ∀ q < 8, Holds8 s'.vg (reg (r + 1) q) fun l => (St H M l (8 * P + (r + 1)))[q]! := by
  intro q hq
  refine holds8_congr ((holds_of).mp (hrel.regs _ _ (done_regs hd q hq))) fun l _ => ?_
  rw [nextT_eval _ _ _ _ _ _ hq, show 8 * P + (r + 1) = 8 * P + r + 1 by omega, St_succ]

/-- An expanding round: round `r` of pass `P`, and the schedule word
sixteen after it. -/
theorem round_stepE {P r : Nat} {s : S} (hl : Layout e s₁) (hM : ∀ l < 8, (M l).length = 16) (hP : P < 6)
    (hr : r < 8) (h : Inv e s₁ H M cnt P r s) :
    ∃ s' tr, execBlock I (sched r ++ round r) s = some (s', tr) ∧ Inv e s₁ H M cnt P (r + 1) s' := by
  obtain ⟨a, ha, hd⟩ := arun_ok (expand_ok r hr)
  obtain ⟨s', tr, hx, hrel⟩ := arun_sound (ctxE hl h hP hr) _ _ _ s h.start ha
  refine ⟨s', tr, hx, ?_⟩
  have g := hrel.same.gpr
  have stored : ∀ k, (a.out k).isSome → k = 16 + r := fun k hk => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
    simpa [planE] using (hrel.out k y hy).1
  have apart : ∀ j < 72, j ≠ 8 * P + (16 + r) → ∀ k, (a.out k).isSome →
      (⟨tBase e + BitVec.ofNat 64 (32 * j), 32⟩ : Region).Disjoint (slotR s (planE r).wb k) := by
    intro j hj hne k hk
    rw [stored k hk]
    simp only [slotR, planE]
    rw [h.rcx_slot]
    exact slot_disjoint _ (by omega) (by omega) hne
  refine ⟨fun g' h₁ h₂ h₃ => by rw [g]; exact h.gpr g' h₁ h₂ h₃, hrel.same.rest.trans h.rest,
    by rw [g]; exact h.rcx, by rw [g]; exact h.r9, by rw [g]; exact h.rax, regs_next hrel hd, ?_, ?_, ?_⟩
  · intro j hj hj'
    by_cases he : j = 8 * P + (16 + r)
    · subst he
      obtain ⟨-, -, hv⟩ := hrel.out (16 + r) _ (done_out hd)
      simp only [planE] at hv
      rw [h.rcx_slot] at hv
      rw [hv, pack_of]
      apply pack8_congr
      intro l hl
      rw [wT_eval]
      have := schedule_succ (M l) (hM l hl) (8 * P + r) (by omega)
      rw [show 8 * P + (16 + r) = 8 * P + r + 16 by omega]
      exact this.symm
    · rw [hrel.read (apart j (by omega) he), h.sched j hj (by omega)]
  · intro i hi
    rw [hrel.read (apart (64 + i) (by omega) (by omega)), h.init i hi]
  · intro x hx
    rw [hrel.mem x fun k hk hc => ?_]
    · exact h.mem x hx
    · rw [stored k hk] at hc
      simp only [slotR, planE] at hc
      rw [h.rcx_slot] at hc
      exact hx (slotT_sub e (by omega) x hc)

/-- A consuming round: round `r` of pass `P`. -/
theorem round_stepC {P r : Nat} {s : S} (hl : Layout e s₁) (hP : P < 8) (hP6 : 6 ≤ P) (hr : r < 8)
    (h : Inv e s₁ H M cnt P r s) :
    ∃ s' tr, execBlock I (round r) s = some (s', tr) ∧ Inv e s₁ H M cnt P (r + 1) s' := by
  obtain ⟨a, ha, hd⟩ := arun_ok (consume_ok r hr)
  obtain ⟨s', tr, hx, hrel⟩ := arun_sound (ctxC hl h hP) _ _ _ s h.start ha
  refine ⟨s', tr, hx, ?_⟩
  have g := hrel.same.gpr
  have none : ∀ k, (a.out k).isSome → False := fun k hk => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hk
    simpa [planC] using (hrel.out k y hy).1
  have mem : s'.vg.mem = s.vg.mem := funext fun x => hrel.mem x fun k hk => absurd hk (fun h' => none k h')
  refine ⟨fun g' h₁ h₂ h₃ => by rw [g]; exact h.gpr g' h₁ h₂ h₃, hrel.same.rest.trans h.rest,
    by rw [g]; exact h.rcx, by rw [g]; exact h.r9, by rw [g]; exact h.rax, regs_next hrel hd, ?_, ?_, ?_⟩
  · intro j hj hj'
    rw [mem]
    exact h.sched j hj (by omega)
  · intro i hi; rw [mem]; exact h.init i hi
  · intro x hx; rw [mem]; exact h.mem x hx

/-! ## A pass -/

theorem rounds_upE {P : Nat} (hl : Layout e s₁) (hM : ∀ l < 8, (M l).length = 16) (hP : P < 6) :
    ∀ n ≤ 8, ∀ s, Inv e s₁ H M cnt P 0 s → ∃ s' tr,
      execBlock I ((List.range n).flatMap fun r => sched r ++ round r) s = some (s', tr) ∧
        Inv e s₁ H M cnt P n s'
  | 0, _, s, h => ⟨s, [], rfl, h⟩
  | n + 1, hn, s, h => by
    obtain ⟨s₂, tr₂, e₂, h₂⟩ := rounds_upE hl hM hP n (by omega) s h
    obtain ⟨s₃, tr₃, e₃, h₃⟩ := round_stepE hl hM hP (by omega : n < 8) h₂
    refine ⟨s₃, tr₂ ++ tr₃, ?_, h₃⟩
    rw [List.range_succ, List.flatMap_append, rind.asm.execBlock_append, e₂]
    simp [e₃]

theorem rounds_upC {P : Nat} (hl : Layout e s₁) (hP : P < 8) (hP6 : 6 ≤ P) :
    ∀ n ≤ 8, ∀ s, Inv e s₁ H M cnt P 0 s → ∃ s' tr,
      execBlock I ((List.range n).flatMap round) s = some (s', tr) ∧ Inv e s₁ H M cnt P n s'
  | 0, _, s, h => ⟨s, [], rfl, h⟩
  | n + 1, hn, s, h => by
    obtain ⟨s₂, tr₂, e₂, h₂⟩ := rounds_upC hl hP hP6 n (by omega) s h
    obtain ⟨s₃, tr₃, e₃, h₃⟩ := round_stepC hl hP hP6 (by omega : n < 8) h₂
    refine ⟨s₃, tr₂ ++ tr₃, ?_, h₃⟩
    rw [List.range_succ, List.flatMap_append, rind.asm.execBlock_append, e₂]
    simp [e₃]

theorem reg_eight (p : Nat) : reg 8 p = reg 0 p := rfl

/-- `next`: RCX and R9 a pass on, and the pass counted. -/
theorem next_step {P : Nat} {s : S} (h : Inv e s₁ H M cnt P 8 s) (h1 : 1 ≤ cnt - P) (h8 : cnt - P ≤ 8) :
    ∃ s' tr, execBlock I next s = some (s', tr) ∧ s'.vg.zf = some (decide (cnt - P = 1)) ∧
      Inv e s₁ H M cnt (P + 1) 0 s' := by
  obtain ⟨t₁, x₁, c₁, v₁, g₁⟩ := exec_add_imm s .rcx 256
  obtain ⟨t₂, x₂, c₂, v₂, g₂⟩ := exec_add_imm t₁ .r9 256
  obtain ⟨t₃, x₃, c₃, v₃, z₃, g₃⟩ := exec_sub_one t₂
  have c := c₁.trans (c₂.trans c₃)
  have hax : t₂.vg.gpr .rax = BitVec.ofNat 64 (cnt - P) := by
    rw [g₂ _ (by decide), g₁ _ (by decide)]; exact h.rax
  obtain ⟨cd, cz⟩ := count_down (cnt - P) h1 h8
  refine ⟨t₃, _, by simp only [next, execBlock, x₁, x₂, x₃, Option.map_some]; rfl, by rw [z₃, hax, cz], ?_⟩
  have b256 : (256 : BitVec 32).signExtend 64 = BitVec.ofNat 64 256 := by decide
  refine ⟨fun g' h₁ h₂ h₃ => ?_, c.rest.trans h.rest, ?_, ?_, ?_, fun q hq => ?_, fun j hj hj' => ?_,
    fun i hi => ?_, fun x hx => ?_⟩
  · rw [g₃ _ h₁, g₂ _ h₃, g₁ _ h₂]; exact h.gpr g' h₁ h₂ h₃
  · rw [g₃ _ (by decide), g₂ _ (by decide), v₁, h.rcx, b256, add_ofNat, show 256 * P + 256 = 256 * (P + 1) by omega]
  · rw [g₃ _ (by decide), v₂, g₁ _ (by decide), h.r9, b256, add_ofNat, show 32 + 256 * P + 256 = 32 + 256 * (P + 1) by omega]
  · rw [v₃, hax, cd, Nat.sub_sub]
  · have := Scal.holds8 c (h.regs q hq)
    rw [reg_eight] at this
    exact holds8_congr this fun l _ => by rw [show 8 * P + 8 = 8 * (P + 1) + 0 by omega]
  · rw [c.mem]; exact h.sched j hj (by omega)
  · rw [c.mem]; exact h.init i hi
  · rw [c.mem]; exact h.mem x hx

theorem expand_pass {P : Nat} {s : S} (hl : Layout e s₁) (hM : ∀ l < 8, (M l).length = 16) (hP : P < 6)
    (h : Inv e s₁ H M 6 P 0 s) :
    ∃ s' tr, Exec I (.block expand) s tr s' ∧ Rind.X86_64.isa.eval (.vg .ne) s' = some (decide (P + 1 < 6)) ∧
      Inv e s₁ H M 6 (P + 1) 0 s' := by
  obtain ⟨s₂, tr₂, e₂, h₂⟩ := rounds_upE hl hM hP 8 (by omega) s h
  obtain ⟨s₃, tr₃, e₃, z₃, h₃⟩ := next_step h₂ (by omega) (by omega)
  refine ⟨s₃, tr₂ ++ tr₃, .block ?_, ?_, h₃⟩
  · rw [show expand = ((List.range 8).flatMap fun r => sched r ++ round r) ++ next from rfl,
      rind.asm.execBlock_append, e₂]
    simp [e₃]
  · have e : 6 - P = 1 ↔ ¬ P + 1 < 6 := by omega
    rw [eval_ne, z₃]
    simp [e]

theorem consume_pass {P : Nat} {s : S} (hl : Layout e s₁) (hP : P < 8) (hP6 : 6 ≤ P)
    (h : Inv e s₁ H M 8 P 0 s) :
    ∃ s' tr, Exec I (.block consume) s tr s' ∧ Rind.X86_64.isa.eval (.vg .ne) s' = some (decide (P + 1 < 8)) ∧
      Inv e s₁ H M 8 (P + 1) 0 s' := by
  obtain ⟨s₂, tr₂, e₂, h₂⟩ := rounds_upC hl hP hP6 8 (by omega) s h
  obtain ⟨s₃, tr₃, e₃, z₃, h₃⟩ := next_step h₂ (by omega) (by omega)
  refine ⟨s₃, tr₂ ++ tr₃, .block ?_, ?_, h₃⟩
  · rw [show consume = ((List.range 8).flatMap round) ++ next from rfl, rind.asm.execBlock_append, e₂]
    simp [e₃]
  · have e : 8 - P = 1 ↔ ¬ P + 1 < 8 := by omega
    rw [eval_ne, z₃]
    simp [e]

/-- The six expanding passes. -/
theorem expand_loop {s : S} (hl : Layout e s₁) (hM : ∀ l < 8, (M l).length = 16) (h : Inv e s₁ H M 6 0 0 s) :
    ∃ s' tr, Exec I (.loop (.block expand) (.vg .ne)) s tr s' ∧ Inv e s₁ H M 6 6 0 s' :=
  loop_run (fun t s => Inv e s₁ H M 6 t 0 s) (· < 6) (fun t => decide (t + 1 < 6))
    (fun _ _ hI hR => expand_pass hl hM hR hI) 5 0 s h (fun i hi => by omega)
    (fun i hi => by simp; omega) (by decide)

/-- `middle`: count the two consuming passes. -/
theorem middle_step {s : S} (h : Inv e s₁ H M 6 6 0 s) :
    ∃ s' tr, execBlock I middle s = some (s', tr) ∧ Inv e s₁ H M 8 6 0 s' := by
  let t : S := { s with vg := s.vg.setReg32 .rax 2 }
  have c : Scal s t := ⟨rfl, rfl, rfl⟩
  refine ⟨t, _, rfl, fun g' h₁ h₂ h₃ => ?_, c.rest.trans h.rest, ?_, ?_, ?_, fun q hq => Scal.holds8 c (h.regs q hq),
    fun j hj hj' => by rw [c.mem]; exact h.sched j hj hj', fun i hi => by rw [c.mem]; exact h.init i hi,
    fun x hx => by rw [c.mem]; exact h.mem x hx⟩
  · simp only [t, State.setReg32, State.setReg, h₁, ↓reduceIte]; exact h.gpr g' h₁ h₂ h₃
  · simp only [t, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]; exact h.rcx
  · simp only [t, State.setReg32, State.setReg, reduceCtorEq, ↓reduceIte]; exact h.r9
  · simp only [t, State.setReg32, State.setReg, ↓reduceIte]; rfl

/-- The two consuming passes. -/
theorem consume_loop {s : S} (hl : Layout e s₁) (h : Inv e s₁ H M 8 6 0 s) :
    ∃ s' tr, Exec I (.loop (.block consume) (.vg .ne)) s tr s' ∧ Inv e s₁ H M 8 8 0 s' :=
  loop_run (fun t s => Inv e s₁ H M 8 t 0 s) (fun t => 6 ≤ t ∧ t < 8) (fun t => decide (t + 1 < 8))
    (fun _ _ hI hR => consume_pass hl hR.2 hR.1 hI) 1 6 s h (fun i hi => by omega)
    (fun i hi => by simp; omega) (by decide)

end rind.x86_64.sha256x8
