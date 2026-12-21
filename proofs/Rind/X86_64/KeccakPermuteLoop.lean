module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakPermuteRound
public import Rind.X86_64.KeccakPermuteLayout
@[expose] public section

/-!
# The 24 rounds of `sha3_keccak4x_avx2::permute`

Each pass of the loop runs the rest of one round (`head`) and the start of
the next (`enter`), whose terms `arun_head` and `arun_enter` give. Round `j`
reads the state at `inBuf e j` and writes `outBuf e j`, the caller's and the
stack's in turn, so a pass's invariant is the round's number, the buffers,
and the state its rows have reached.
-/

open VG VG.X86_64 Rind.X86_64.KeccakPermute rind.spec rind.x86_64.asm

namespace rind.x86_64.keccakPermute

/-! ## Scalar steps -/

/-- `t` differs from `s` at most in the general registers and flags. -/
structure Scal (s t : S) : Prop where
  vg : t.vg = { s.vg with gpr := t.vg.gpr, cf := t.vg.cf, zf := t.vg.zf, sf := t.vg.sf, of := t.vg.of }
  lo : t.lo = s.lo
  k : t.k = s.k

theorem Scal.mem {s t : S} (h : Scal s t) : t.vg.mem = s.vg.mem := by rw [h.vg]
theorem Scal.xmm {s t : S} (h : Scal s t) : t.vg.xmm = s.vg.xmm := by rw [h.vg]
theorem Scal.ymmHi {s t : S} (h : Scal s t) : t.vg.ymmHi = s.vg.ymmHi := by rw [h.vg]

theorem Scal.holds {s t : S} (h : Scal s t) {r : XReg} {f : Nat → BitVec 64} (hr : Holds s.vg r f) :
    Holds t.vg r f := by
  unfold Holds at *; rw [h.xmm, h.ymmHi]; exact hr

/-- Everything but the vector registers, the general registers and flags,
and memory. -/
def restOf (s : S) :=
  (s.vg.rd, s.vg.wr, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.unknowns, s.vg.syms, s.lo, s.k)

theorem Scal.rest {s t : S} (h : Scal s t) : restOf t = restOf s := by
  unfold restOf; rw [h.vg, h.lo, h.k]

theorem Same.rest {s t : S} (h : Same s t) : restOf t = restOf s := by
  unfold restOf; rw [h.vg, h.lo, h.k]

/-! ## Rebasing a block's facts -/

theorem Rel.rebase {L : Nat → Nat → BitVec 64} {rc : BitVec 64} {s₀ s t : S} {a : Abs} (h : Rel L rc s₀ a s) (ht : Scal s t)
    (hsi : t.vg.gpr .rsi = s₀.vg.gpr .rsi) : Rel L rc t a t where
  same := Same.refl t
  mem _ _ := rfl
  regs r u hu := ht.holds (h.regs r u hu)
  out k u hu := by
    obtain ⟨hk, hv⟩ := h.out k u hu
    refine ⟨hk, ?_⟩
    rw [at_, hsi, ht.mem]; exact hv

/-- What `done` checked. -/
theorem done_out {a : Abs} {ks : List Nat} {p : Bool} (h : done a ks p = true) :
    ∀ k ∈ ks, a.out k = some (nextT k) := by
  intro k hk
  simp only [done, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1 k hk

theorem done_regs {a : Abs} {ks : List Nat} (h : done a ks true = true) :
    ∀ x < 5, a.regs (c x) = some (parT nextT x) := by
  intro x hx
  simp only [done, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or,
    List.mem_range] at h
  exact h.2 x hx

/-- `start`'s registers: the parities, in YMM0–YMM4. -/
theorem start_regs (r : XReg) (t : T) (h : start.regs r = some t) : ∃ x < 5, r = c x ∧ t = parT .lane x := by
  cases r <;> simp only [start, reduceCtorEq, ↓reduceIte, Option.some.injEq] at h <;>
    exact ⟨_, by decide, rfl, h.symm⟩

/-! ## The values the terms take -/

/-- Lane `k` of state `i` after `j` rounds. -/
def St (S0 : Nat → List (BitVec 64)) (j i k : Nat) : BitVec 64 := (keccak j (S0 i))[k]!

def rcs (j : Nat) : BitVec 64 := keccakRoundConstants[j]!

theorem length_keccakRound (r : BitVec 64) (l : List (BitVec 64)) : (keccakRound r l).length = 25 := by
  simp [keccakRound]

theorem length_keccak (n : Nat) (l : List (BitVec 64)) (h : l.length = 25) : (keccak n l).length = 25 := by
  cases n with
  | zero => exact h
  | succ n => exact length_keccakRound _ _

theorem map_range_get (l : List (BitVec 64)) (h : l.length = 25) : (List.range 25).map (fun k => l[k]!) = l := by
  apply List.ext_getElem (by simp [h])
  intro n h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  exact getElem!_pos l n (by omega)

/-- A round's terms take the next state's lanes. -/
theorem eval_nextT (S0 : Nat → List (BitVec 64)) (hS : ∀ i, (S0 i).length = 25) (j k : Nat) (hk : k < 25)
    (i : Nat) : (nextT k).eval (St S0 j i) (rcs j) = St S0 (j + 1) i k := by
  have e := congrArg (·[k]!) (nextT_eval (St S0 j i) (rcs j))
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] at e
  simp only [Option.map_some, Option.getD_some] at e
  rw [e, show (List.range 25).map (St S0 j i) = keccak j (S0 i) from map_range_get _ (length_keccak _ _ (hS i))]
  rfl

theorem val_parT (S0 : Nat → List (BitVec 64)) (hS : ∀ i, (S0 i).length = 25) (j x : Nat) (hx : x < 5)
    (i : Nat) : val (St S0 j) (rcs j) (parT nextT x) i = val (St S0 (j + 1)) (rcs (j + 1)) (parT .lane x) i := by
  simp only [val, parT, T.eval]
  rw [eval_nextT S0 hS j x (by omega), eval_nextT S0 hS j (x + 5) (by omega),
    eval_nextT S0 hS j (x + 10) (by omega), eval_nextT S0 hS j (x + 15) (by omega),
    eval_nextT S0 hS j (x + 20) (by omega)]

/-! ## The layout -/

/-- `and rsp, -32`. -/
def aligned (e : S) : Addr := e.vg.gpr .rsp &&& (0xffffffe0#32).signExtend 64
def tBase (e : S) : Addr := aligned e - 800
def bufT (e : S) : Region := ⟨tBase e, 800⟩

/-- The state round `j` reads: the caller's in even rounds, the stack's in odd. -/
def inBuf (e : S) (j : Nat) : Addr := if j % 2 = 0 then aBase e else tBase e
/-- The state round `j` writes. -/
def outBuf (e : S) (j : Nat) : Addr := if j % 2 = 0 then tBase e else aBase e

theorem outBuf_eq (e : S) (j : Nat) : outBuf e j = inBuf e (j + 1) := by
  unfold outBuf inBuf
  by_cases h : j % 2 = 0
  · simp only [h, show (j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  · simp only [h, show (j + 1) % 2 = 0 by omega, ↓reduceIte]

theorem inBuf_eq (e : S) (j : Nat) : inBuf e j = outBuf e (j + 1) := by
  unfold outBuf inBuf
  by_cases h : j % 2 = 0
  · simp only [h, show (j + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  · simp only [h, show (j + 1) % 2 = 0 by omega, ↓reduceIte]

/-- What the setup leaves for the rounds, `s₁` being the state after its
scalar part: the buffers, writable or readable and apart, and the
constants. -/
structure Layout (e s₁ : S) : Prop where
  r8 : s₁.vg.gpr .r8 = kBase e
  aIn : InRegions s₁.vg.wr (aBase e) 800
  tIn : InRegions s₁.vg.wr (tBase e) 800
  kIn : InRegions s₁.vg.rd (kBase e) 832
  at_ : (bufA e).Disjoint (bufT e)
  ka : (bufK e).Disjoint (bufA e)
  kt : (bufK e).Disjoint (bufT e)
  rot8 : s₁.vg.mem.readW (kBase e) 256 = rho8Hi ++ rho8Lo
  rot56 : s₁.vg.mem.readW (kBase e + 32) 256 = rho56Hi ++ rho56Lo
  rc : ∀ j < 24, s₁.vg.mem.readW (kBase e + BitVec.ofNat 64 (64 + 32 * j)) 256 = pack fun _ => rcs j

/-- What the rounds keep of `s₁`. -/
structure Kept (e s₁ s : S) : Prop where
  gpr : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → s.vg.gpr r = s₁.vg.gpr r
  rest : restOf s = restOf s₁
  mem : ∀ x, ¬ (bufA e).Contains x 1 → ¬ (bufT e).Contains x 1 → s.vg.mem x = s₁.vg.mem x

theorem Kept.rd {e s₁ s : S} (h : Kept e s₁ s) : s.vg.rd = s₁.vg.rd := congrArg (·.1) h.rest
theorem Kept.wr {e s₁ s : S} (h : Kept e s₁ s) : s.vg.wr = s₁.vg.wr := congrArg (·.2.1) h.rest

theorem inRegions_left {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_left _ hr, hc⟩

theorem inRegions_right {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions ws a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

theorem sub_offset {base : Addr} {o n len : Nat} (h : o + n ≤ len) :
    Region.Sub ⟨base + BitVec.ofNat 64 o, n⟩ ⟨base, len⟩ := by
  intro a ha
  simp only [Region.Contains] at *
  have e : a - base = (a - (base + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem contains_offset {base : Addr} {o n len : Nat} (h : o + n ≤ len) :
    Region.Contains ⟨base, len⟩ (base + BitVec.ofNat 64 o) n := by
  simp only [Region.Contains, add_sub_left, BitVec.toNat_ofNat]
  omega

theorem Kept.readK {e s₁ s : S} (hk : Kept e s₁ s) (hl : Layout e s₁) {a : Addr} {n : Nat}
    (h : (bufK e).Contains a n) : s.vg.mem.readW a (8 * n) = s₁.vg.mem.readW a (8 * n) := by
  unfold Mem.readW
  rw [show 8 * n / 8 = n by omega]
  congr 1
  exact rind.asm.read_in h fun x hx => hk.mem x (hl.ka x hx) (hl.kt x hx)

theorem bufs (e : S) (j : Nat) :
    (⟨inBuf e j, 800⟩ = bufA e ∧ (⟨outBuf e j, 800⟩ : Region) = bufT e) ∨
      (⟨inBuf e j, 800⟩ = bufT e ∧ (⟨outBuf e j, 800⟩ : Region) = bufA e) := by
  unfold inBuf outBuf
  by_cases h : j % 2 = 0
  · left; simp only [h, ↓reduceIte]; exact ⟨rfl, rfl⟩
  · right; simp only [h, ↓reduceIte]; exact ⟨rfl, rfl⟩

theorem Layout.apart {e s₁ : S} (hl : Layout e s₁) (j : Nat) :
    Region.Disjoint ⟨inBuf e j, 800⟩ ⟨outBuf e j, 800⟩ := by
  rcases bufs e j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  · exact hl.at_
  · exact hl.at_.symm

theorem Layout.kApart {e s₁ : S} (hl : Layout e s₁) (j : Nat) :
    (bufK e).Disjoint ⟨outBuf e j, 800⟩ := by
  rcases bufs e j with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> rw [h₂]
  · exact hl.kt
  · exact hl.ka

theorem Layout.inIn {e s₁ : S} (hl : Layout e s₁) (j : Nat) : InRegions s₁.vg.wr (inBuf e j) 800 := by
  unfold inBuf; split
  · exact hl.aIn
  · exact hl.tIn

theorem Layout.outIn {e s₁ : S} (hl : Layout e s₁) (j : Nat) : InRegions s₁.vg.wr (outBuf e j) 800 := by
  unfold outBuf; split
  · exact hl.tIn
  · exact hl.aIn

/-- Outside both buffers is outside the one a round writes. -/
theorem outside_out (e : S) (j : Nat) {x : Addr} (ha : ¬ (bufA e).Contains x 1) (ht : ¬ (bufT e).Contains x 1) :
    ¬ Region.Contains ⟨outBuf e j, 800⟩ x 1 := by
  rcases bufs e j with ⟨-, h₂⟩ | ⟨-, h₂⟩ <;> rw [h₂]
  · exact ht
  · exact ha

/-- Round `j`'s inputs. -/
theorem mkCtx {e s₁ s : S} (hl : Layout e s₁) (hk : Kept e s₁ s) {S0 : Nat → List (BitVec 64)} {j : Nat}
    (hj : j < 24) (hdi : s.vg.gpr .rdi = inBuf e j) (hsi : s.vg.gpr .rsi = outBuf e j)
    (hdx : s.vg.gpr .rdx = kBase e + BitVec.ofNat 64 (64 + 32 * j))
    (lanes : ∀ k < 25, s.vg.mem.readW (inBuf e j + BitVec.ofNat 64 (32 * k)) 256 = pack fun i => St S0 j i k) :
    Ctx (St S0 j) (rcs j) s := by
  have h8 : s.vg.gpr .r8 = kBase e := (hk.gpr .r8 (by decide) (by decide) (by decide) (by decide)).trans hl.r8
  have dst_eq : dst s = ⟨outBuf e j, 800⟩ := by rw [dst, hsi]
  have rcSub : Region.Sub ⟨kBase e + BitVec.ofNat 64 (64 + 32 * j), 32⟩ (bufK e) :=
    sub_offset (by omega)
  have tSub : Region.Sub ⟨s.vg.gpr .r8, 64⟩ (bufK e) := by
    intro a ha; rw [h8] at ha; simp only [Region.Contains, bufK] at *; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk'; rw [at_, hdi]; exact lanes k hk'
  · rw [hdx]
    exact (hk.readK hl (n := 32) (contains_offset (by omega))).trans (hl.rc j hj)
  · rw [h8]
    exact (hk.readK hl (n := 32) (by simp [Region.Contains, bufK])).trans hl.rot8
  · rw [h8]
    exact (hk.readK hl (n := 32) (contains_offset (o := 32) (by omega))).trans hl.rot56
  · rw [hk.rd, hk.wr, hdi]; exact inRegions_right (hl.inIn j)
  · rw [hk.wr, hsi]; exact hl.outIn j
  · rw [hk.rd, hdx]; exact inRegions_left (inRegions_sub hl.kIn (by omega))
  · rw [hk.rd, h8]
    obtain ⟨r, hr, hc⟩ := hl.kIn
    exact inRegions_left ⟨r, hr, by simp only [Region.Contains] at *; omega⟩
  · rw [hdi, dst_eq]; exact hl.apart j
  · rw [hdx, dst_eq]; exact (hl.kApart j).sub_left rcSub
  · rw [dst_eq]; exact (hl.kApart j).sub_left tSub

/-! ## A round, in two halves -/

/-- Before round `j`'s `enter`: the state after `j` rounds at `inBuf e j`,
and its parities. -/
structure Start (e s₁ : S) (S0 : Nat → List (BitVec 64)) (j : Nat) (s : S) : Prop where
  kept : Kept e s₁ s
  rdi : s.vg.gpr .rdi = inBuf e j
  rsi : s.vg.gpr .rsi = outBuf e j
  rdx : s.vg.gpr .rdx = kBase e + BitVec.ofNat 64 (64 + 32 * j)
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (24 - j)
  lanes : ∀ k < 25, s.vg.mem.readW (inBuf e j + BitVec.ofNat 64 (32 * k)) 256 = pack fun i => St S0 j i k
  pars : ∀ x < 5, Holds s.vg (c x) (val (St S0 j) (rcs j) (parT .lane x))

/-- After round `j`'s `enter`, which has counted it: what `entered` says. -/
structure Mid (e s₁ : S) (S0 : Nat → List (BitVec 64)) (j : Nat) (s : S) : Prop where
  kept : Kept e s₁ s
  rdi : s.vg.gpr .rdi = inBuf e j
  rsi : s.vg.gpr .rsi = outBuf e j
  rdx : s.vg.gpr .rdx = kBase e + BitVec.ofNat 64 (64 + 32 * j)
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (23 - j)
  zf : s.vg.zf = some (decide (j = 23))
  lanes : ∀ k < 25, s.vg.mem.readW (inBuf e j + BitVec.ofNat 64 (32 * k)) 256 = pack fun i => St S0 j i k
  rel : Rel (St S0 j) (rcs j) s entered s

theorem sub_rax (j : Nat) (hj : j < 24) :
    (((BitVec.ofNat 64 (24 - j)).setWidth 32 - (1#32)).setWidth 64 = BitVec.ofNat 64 (23 - j)) ∧
      ((((BitVec.ofNat 64 (24 - j)).setWidth 32 - (1#32)) == 0) = decide (j = 23)) := by
  interval_cases j <;> decide

/-- The block's facts carry over to `t`, a scalar step after it. -/
theorem kept_step {e s₁ s s₃ t : S} {L : Nat → Nat → BitVec 64} {rc : BitVec 64} {a : Abs} {j : Nat}
    (hk : Kept e s₁ s) (hsi : s.vg.gpr .rsi = outBuf e j) (hr : Rel L rc s a s₃) (ht : Scal s₃ t)
    (hg : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → t.vg.gpr r = s₃.vg.gpr r) : Kept e s₁ t where
  gpr r h₁ h₂ h₃ h₄ := by rw [hg r h₁ h₂ h₃ h₄, hr.same.gpr]; exact hk.gpr r h₁ h₂ h₃ h₄
  rest := ht.rest.trans (hr.same.rest.trans hk.rest)
  mem x ha hb := by
    rw [ht.mem, hr.mem x (by rw [dst, hsi]; exact outside_out e j ha hb)]
    exact hk.mem x ha hb

/-- `enter`: θ and the first row of round `j`, counted. -/
theorem enter_step {e s₁ s : S} {S0 : Nat → List (BitVec 64)} {j : Nat} (hl : Layout e s₁) (hj : j < 24)
    (h : Start e s₁ S0 j s) : ∃ s' tr, execBlock I enter s = some (s', tr) ∧ Mid e s₁ S0 j s' := by
  have ctx := mkCtx hl h.kept hj h.rdi h.rsi h.rdx h.lanes
  have rel₀ : Rel (St S0 j) (rcs j) s start s := by
    refine ⟨Same.refl s, fun _ _ => rfl, fun r t ht => ?_, fun k t ht => by simp [start] at ht⟩
    obtain ⟨x, hx, rfl, rfl⟩ := start_regs r t ht
    exact h.pars x hx
  obtain ⟨s₃, tr, hx, hr⟩ := arun_sound ctx enterVec start entered s rel₀ arun_enter
  obtain ⟨hrax, hzf⟩ := sub_rax j hj
  have hax : s₃.vg.gpr .rax = BitVec.ofNat 64 (24 - j) := by rw [hr.same.gpr]; exact h.rax
  let a := (s₃.vg.gpr .rax).setWidth 32
  let v := a - 1#32
  let s₄ : S := { s₃ with vg := (arithFlags s₃.vg v (a.toNat < (1#32).toNat) (subOverflow a 1#32 v)).setReg32 .rax v }
  have ht : Scal s₃ s₄ := ⟨rfl, rfl, rfl⟩
  have hg : ∀ r, r ≠ .rax → s₄.vg.gpr r = s₃.vg.gpr r := fun r hr' => by
    simp [s₄, State.setReg32, State.setReg, hr']
  have g₃ := hr.same.gpr
  refine ⟨s₄, tr ++ [], ?_, ⟨kept_step h.kept h.rsi hr ht fun r h₁ _ _ _ => hg r h₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [enter_eq, rind.asm.execBlock_append, hx]
    rfl
  · rw [hg _ (by decide), g₃]; exact h.rdi
  · rw [hg _ (by decide), g₃]; exact h.rsi
  · rw [hg _ (by decide), g₃]; exact h.rdx
  · simp only [s₄, State.setReg32, State.setReg, ↓reduceIte, v, a, hax]; exact hrax
  · simp only [s₄, State.setReg32, State.setReg, arithFlags, State.setFlags, v, a, hax, hzf]
  · intro k hk
    rw [ht.mem, ← h.rdi]
    exact (read_apart (n := 32) (slot_contains _ hk) ctx.srcApart hr.mem).trans (by rw [h.rdi]; exact h.lanes k hk)
  · exact hr.rebase ht (by rw [hg _ (by decide), g₃])

/-- `head`: the rest of round `j`, the next round's parities, and the
buffers swapped. -/
theorem head_step {e s₁ s : S} {S0 : Nat → List (BitVec 64)} {j : Nat} (hl : Layout e s₁)
    (hS : ∀ i, (S0 i).length = 25) (hj : j < 23) (h : Mid e s₁ S0 j s) :
    ∃ s' tr, execBlock I head s = some (s', tr) ∧ Start e s₁ S0 (j + 1) s' := by
  have ctx := mkCtx hl h.kept (by omega) h.rdi h.rsi h.rdx h.lanes
  obtain ⟨s₃, tr, hx, hr⟩ := arun_sound ctx headVec entered headed s h.rel arun_head
  have g₃ := hr.same.gpr
  let s₄ : S := { s₃ with vg := (s₃.vg.setReg .rdi (s₃.vg.gpr .rsi)).setReg .rsi (s₃.vg.gpr .rdi) }
  let v := s₄.vg.gpr .rdx + (32#32).signExtend 64
  let s₅ : S := { s₄ with vg := (arithFlags s₄.vg v (2 ^ 64 ≤ (s₄.vg.gpr .rdx).toNat + ((32#32).signExtend 64).toNat)
    (addOverflow (s₄.vg.gpr .rdx) ((32#32).signExtend 64) v)).setReg .rdx v }
  have ht : Scal s₃ s₅ := ⟨rfl, rfl, rfl⟩
  have hg : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → s₅.vg.gpr r = s₃.vg.gpr r := fun r h₁ h₂ h₃ => by
    simp [s₅, s₄, State.setReg, h₁, h₂, h₃]
  have mem := ht.mem
  refine ⟨s₅, tr ++ ([] ++ []), ?_, ⟨kept_step h.kept h.rsi hr ht fun r _ h₂ h₃ h₄ => hg r h₂ h₃ h₄,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [head_eq, rind.asm.execBlock_append, hx]
    rfl
  · simp only [s₅, s₄, State.setReg, reduceCtorEq, ↓reduceIte, g₃, h.rsi]; exact outBuf_eq e j
  · simp only [s₅, s₄, State.setReg, reduceCtorEq, ↓reduceIte, g₃, h.rdi]; exact inBuf_eq e j
  · simp only [s₅, s₄, v, State.setReg, reduceCtorEq, ↓reduceIte, g₃, h.rdx]
    rw [show (32#32).signExtend 64 = BitVec.ofNat 64 32 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [hg _ (by decide) (by decide) (by decide), g₃, h.rax]; congr 1; omega
  · intro k hk
    rw [mem, ← outBuf_eq, ← h.rsi]
    obtain ⟨-, hv⟩ := hr.out k (nextT k) (done_out headed_done k (List.mem_range.mpr hk))
    rw [at_] at hv
    rw [hv]; congr 1; funext i
    exact eval_nextT S0 hS j k hk i
  · intro x hx
    have hh := hr.regs (c x) _ (done_regs headed_done x hx)
    have e : val (St S0 j) (rcs j) (parT nextT x) = val (St S0 (j + 1)) (rcs (j + 1)) (parT .lane x) :=
      funext (val_parT S0 hS j x hx)
    rw [e] at hh
    exact ht.holds hh

theorem eval_ne (s : S) : Rind.X86_64.isa.eval (.vg .ne) s = s.vg.zf.map (!·) := rfl

/-- One pass of the loop: the rest of round `j`, and the start of the next. -/
theorem pass {e s₁ s : S} {S0 : Nat → List (BitVec 64)} {j : Nat} (hl : Layout e s₁)
    (hS : ∀ i, (S0 i).length = 25) (hj : j < 23) (h : Mid e s₁ S0 j s) :
    ∃ s' tr, Exec I (.seq (.block head) (.block enter)) s tr s' ∧
      Rind.X86_64.isa.eval (.vg .ne) s' = some (decide (j + 1 < 23)) ∧ Mid e s₁ S0 (j + 1) s' := by
  obtain ⟨s₂, tr₁, e₁, h₂⟩ := head_step hl hS hj h
  obtain ⟨s₃, tr₂, e₂, h₃⟩ := enter_step hl (by omega) h₂
  refine ⟨s₃, _, .seq (.block e₁) (.block e₂), ?_, h₃⟩
  rw [eval_ne, h₃.zf]
  simp only [Option.map_some, Option.some.injEq]
  rw [← decide_not]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- The rounds: `enter`, then `head; enter` while rounds remain. -/
theorem rounds {e s₁ s : S} {S0 : Nat → List (BitVec 64)} (hl : Layout e s₁) (hS : ∀ i, (S0 i).length = 25)
    (h : Start e s₁ S0 0 s) :
    ∃ s' tr, Exec I (.seq (.block enter) (.ite (.vg .ne) (.loop (.seq (.block head) (.block enter)) (.vg .ne))
      (.block []))) s tr s' ∧ Mid e s₁ S0 23 s' := by
  obtain ⟨s₂, tr₁, e₁, h₂⟩ := enter_step hl (by decide) h
  obtain ⟨s', tr, e', h'⟩ := loop_run (Mid e s₁ S0) (· < 23) (fun t => decide (t + 1 < 23))
    (fun t s ht hr => pass hl hS hr ht) 22 0 s₂ h₂ (fun i hi => by omega) (fun i hi => by simp; omega)
    (by decide)
  refine ⟨s', _, .seq (.block e₁) (.iteT ?_ e'), h'⟩
  rw [eval_ne, h₂.zf]; rfl

end rind.x86_64.keccakPermute
