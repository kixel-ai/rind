module
public import Rind.X86_64.Sha1Ssse3Feed
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-!
# Any positive number of blocks

The loop is entered after its first half, so its invariant holds between
rounds 67 and 68: the block in progress is `M`, begun from the state in
memory, and `n` more blocks are at `r9`.
-/

namespace rind.x86_64.sha1ssse3

open VG.X86_64 hiding word
open VG Rind.X86_64.Sha1Ssse3 rind.x86_64.asm rind.spec.holSha1
open rind.spec (words blocks)
open rind.x86_64.sha1 (word at4 at4_in slots stateAt digest digest_keep memoryBytes_keep memoryBytes_add stored stored_ok
  blocks_step within)

variable {M H : List (BitVec 32)} {s u : S} {n : Nat}

/-- What the whole loop keeps. -/
def outer (s : S) := (s.vg.rd, s.vg.wr, s.lo, s.k, s.vg.syms, upper s.vg, s.vg.gpr .rsp, s.vg.gpr .r8,
  s.vg.gpr .r10, s.vg.gpr .r11, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15)

theorem outer_of (h : env u = env s) : outer u = outer s := by
  simp only [env, outer, Prod.mk.injEq] at h ⊢
  tauto

/-- The state and the `n` blocks left at `r9`, apart from each other, the stack and the table. -/
structure Buffers (s : S) (n : Nat) : Prop where
  table : Table s
  stack : Stack s
  state : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .r8) 20
  input : ∃ r ∈ s.vg.rd, r.Contains (s.vg.gpr .r9) (64 * n)
  limit : s.vg.gpr .r10 = s.vg.gpr .r9 + BitVec.ofNat 64 (64 * n)
  small : 64 * n < 2 ^ 64
  apart : (stateAt (s.vg.gpr .r8)).Disjoint (slots (s.vg.gpr .rsp))
  tableState : ∀ i < 5, (⟨keyAt (s.vg.gpr .r14) i, 16⟩ : Region).Disjoint (stateAt (s.vg.gpr .r8))
  inputStack : (⟨s.vg.gpr .r9, 64 * n⟩ : Region).Disjoint (slots (s.vg.gpr .rsp))
  inputState : (⟨s.vg.gpr .r9, 64 * n⟩ : Region).Disjoint (stateAt (s.vg.gpr .r8))

/-- All that a block writes. -/
def Writes (s : S) (m' : Mem) : Prop :=
  VG.Frame [stateAt (s.vg.gpr .r8), slots (s.vg.gpr .rsp)] s.vg.mem m'

theorem Buffers.keep (h : Buffers s n) (e : outer u = outer s) (r9 : u.vg.gpr .r9 = s.vg.gpr .r9)
    (f : Writes s u.vg.mem) : Buffers u n := by
  simp only [outer, Prod.mk.injEq] at e
  obtain ⟨rd, wr, -, -, -, -, sp, r8, r10, -, -, -, r14, -⟩ := e
  have key (i : Nat) (hi : i < 5) : u.vg.mem.readW (keyAt (s.vg.gpr .r14) i) 128 =
      s.vg.mem.readW (keyAt (s.vg.gpr .r14) i) 128 :=
    f.readW (r := ⟨keyAt (s.vg.gpr .r14) i, 16⟩) (Region.contains_self _ _) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨h.tableState i hi, h.stack.apart i hi⟩) (by decide)
  constructor <;> try simp only [rd, wr, sp, r8, r9, r10, r14]
  · constructor <;> simp only [rd, wr, r14]
    · exact h.table.align
    · exact h.table.read
    · exact fun i hi => (key i (by omega)).trans (h.table.key i hi)
    · exact (key 4 (by decide)).trans h.table.swap
  · constructor <;> simp only [wr, sp, r14]
    · exact h.stack.align
    · exact h.stack.write
    · exact h.stack.apart
  · exact h.state
  · exact h.input
  · exact h.limit
  · exact h.small
  · exact h.apart
  · exact h.tableState
  · exact h.inputStack
  · exact h.inputState

theorem rest_sub (a : Addr) (n : Nat) :
    Region.Sub ⟨a + BitVec.ofNat 64 64, 64 * n⟩ ⟨a, 64 * (n + 1)⟩ := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  bv_omega

/-- Take a block from the message. -/
theorem Buffers.next (h : Buffers s (n + 1)) (e : outer u = outer s)
    (r9 : u.vg.gpr .r9 = s.vg.gpr .r9 + BitVec.ofNat 64 64) (f : u.vg.mem = s.vg.mem) : Buffers u n := by
  simp only [outer, Prod.mk.injEq] at e
  obtain ⟨rd, wr, -, -, -, -, sp, r8, r10, -, -, -, r14, -⟩ := e
  have small := h.small
  constructor <;> try simp only [rd, wr, sp, r8, r9, r10, r14, f]
  · constructor <;> simp only [rd, wr, r14, f]
    · exact h.table.align
    · exact h.table.read
    · exact h.table.key
    · exact h.table.swap
  · constructor <;> simp only [wr, sp, r14]
    · exact h.stack.align
    · exact h.stack.write
    · exact h.stack.apart
  · exact h.state
  · obtain ⟨r, hr, hc⟩ := h.input
    refine ⟨r, hr, ?_⟩
    simp only [Region.Contains] at hc ⊢
    rw [show s.vg.gpr .r9 + BitVec.ofNat 64 64 - r.base = s.vg.gpr .r9 - r.base + BitVec.ofNat 64 64 by bv_omega,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le ((s.vg.gpr .r9 - r.base).toNat + 64 % 2 ^ 64) (2 ^ 64)
    omega
  · rw [h.limit, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 + 64 * n = 64 * (n + 1) by omega]
  · omega
  · exact h.apart
  · exact h.tableState
  · exact h.inputStack.sub_left (rest_sub _ _)
  · exact h.inputState.sub_left (rest_sub _ _)

/-! ## Rounds 0 to 67 -/

/-- Between rounds 67 and 68 of the block `M`, begun from the state in memory. -/
structure Paused (M : List (BitVec 32)) (s : S) (n : Nat) : Prop where
  mid : Mid M (digest s.vg.mem (s.vg.gpr .r8)) s s 17
  buffers : Buffers s n

theorem Mid.rebase {j : Nat} (h : Mid M H s u j) : Mid M H u u j :=
  ⟨h.work, h.ring, h.table, h.stack, .refl _ _, rfl⟩

def enter : List Ins :=
  [ror .rbx 2, x (.pshufd .xmm4 .xmm0 238), alu .xor .rsi .rdx, bin .movdqa .xmm8 .xmm3,
   bin .paddd .xmm9 .xmm3, mov .rdi (.reg .rax)]

theorem main_split : main = (enter ++ (List.range 17).flatMap group) ++ [.vg (.alu .cmp .r9 (.reg .r10))] := rfl

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

local macro "enter_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [$xs,*, enter, bin, x, mov, alu, ror, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec,
    XOp.exec, execAlu32, execShift32, readSrc32, State.setReg32, eval_movdqa, Option.bind_some, Option.map_some,
    show (1 ≤ 2 ∧ 2 ≤ 31) = True from by decide, gpr_setXmm, gpr_setReg, gpr_setFlags, gpr_arithFlags,
    mem_setXmm, mem_setReg, mem_setFlags, mem_arithFlags, xmm_setReg, xmm_setFlags, xmm_arithFlags,
    State.setXmm, low_extend, reduceCtorEq, ↓reduceIte])

theorem enter_run (h : Start M H s) (tb : Table s) (st : Stack s) :
    ∃ u, Runs enter s u ∧ Mid M H s u 0 ∧ Vec M u 0 := by
  obtain ⟨ha, hb, hc, hd, he, ht, f⟩ := h
  simp only [word] at ha hb hc hd he ht
  have x0 : s.vg.xmm .xmm0 = quad M 0 := f.swapped 0 (by decide)
  have x1 : s.vg.xmm .xmm1 = quad M 1 := f.swapped 1 (by decide)
  have x2 : s.vg.xmm .xmm2 = quad M 2 := f.swapped 2 (by decide)
  have x3 : s.vg.xmm .xmm3 = quad M 3 := f.swapped 3 (by decide)
  have x9 := f.key
  have c3 : XBinOp.eval .paddd (constant 0) (quad M 3) = keyed M 3 := by
    rw [keyed, show constant 3 = constant 0 by decide +kernel]
  apply runs_of_eq
  · rw [execBlock_acc]
    enter_simp [word]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, .refl _ _, rfl⟩, ?_, fun _ => ?_, fun h => absurd h (by decide),
      fun h => absurd h (by decide), ?_⟩
    · constructor
      · exact ha
      · refine (low_extend _).trans ?_
        rw [hb, ror_two]; rfl
      · exact hc
      · exact hd
      · exact he
      · refine (low_extend _).trans ?_
        change BitVec.setWidth 32 (s.vg.gpr .rsi) ^^^ BitVec.setWidth 32 (s.vg.gpr .rdx) = _
        rw [ht, hd]; rfl
      · exact fun _ => (low_extend _).trans ha
    · exact fun q _ hq _ => f.ring q (by omega)
    · exact ⟨tb.align, tb.read, tb.key, tb.swap⟩
    · exact ⟨st.align, st.write, st.apart⟩
    · intro q _ hq
      interval_cases q
      · exact x0
      · exact x1
      · exact x2
      · exact x3
    · refine ⟨?_, ?_, ?_⟩
      · change shufDwords (s.vg.xmm .xmm0) 238 = _
        rw [x0]
      · exact x3
      · change XBinOp.eval .paddd (s.vg.xmm .xmm9) (s.vg.xmm .xmm3) = _
        rw [x9, x3, c3]
    · exact fun q _ hq _ => f.ring q (by omega)

/-- `main` runs a prepared block up to round 67, then tests for another. -/
theorem main_run (h : Start M (digest s.vg.mem (s.vg.gpr .r8)) s) (b : Buffers s n) :
    ∃ u, Runs main s u ∧ Paused M u n ∧ env u = env s ∧ VG.Frame [slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem ∧
      digest u.vg.mem (s.vg.gpr .r8) = digest s.vg.mem (s.vg.gpr .r8) ∧ I.eval (.vg .ne) u = some (n != 0) := by
  obtain ⟨a, run₀, ma, va⟩ := enter_run h b.table b.stack
  obtain ⟨c, run₁, mc⟩ := groups_run ma va
  have dig : digest c.vg.mem (s.vg.gpr .r8) = digest s.vg.mem (s.vg.gpr .r8) :=
    digest_keep mc.mem (by simpa using b.apart)
  have buf := b.keep (outer_of mc.env) (congrArg (·.2.2.2.2.2.2.2.2.1) mc.env) (mc.mem.mono (by simp))
  have r8 : c.vg.gpr .r8 = s.vg.gpr .r8 := congrArg (·.2.2.2.2.2.2.2.1) mc.env
  let v := arithFlags c.vg (c.vg.gpr .r9 - c.vg.gpr .r10)
    (decide ((c.vg.gpr .r9).toNat < (c.vg.gpr .r10).toNat))
    (subOverflow (c.vg.gpr .r9) (c.vg.gpr .r10) (c.vg.gpr .r9 - c.vg.gpr .r10))
  let u : S := { c with vg := v }
  have last : Runs [.vg (.alu .cmp .r9 (.reg .r10))] c u := ⟨_, rfl⟩
  have work : Work M (digest u.vg.mem (u.vg.gpr .r8)) u (4 * 17) := by
    change Work M (digest c.vg.mem (c.vg.gpr .r8)) u (4 * 17)
    rw [r8, dig]
    exact mc.work.congr rfl
  refine ⟨u, by rw [main_split]; exact (run₀.append run₁).append last, ⟨⟨work, mc.ring, ?_, ?_, .refl _ _, rfl⟩,
    buf.keep rfl rfl (.refl _ _)⟩, mc.env, mc.mem, dig, ?_⟩
  · exact (buf.keep (u := u) rfl rfl (.refl _ _)).table
  · exact (buf.keep (u := u) rfl rfl (.refl _ _)).stack
  · change some (!(c.vg.gpr .r9 - c.vg.gpr .r10 == 0)) = _
    have small := buf.small
    rw [buf.limit]
    by_cases e : n = 0
    · subst e; simp
    · have ne : c.vg.gpr .r9 - (c.vg.gpr .r9 + BitVec.ofNat 64 (64 * n)) ≠ 0 := by bv_omega
      rw [beq_eq_false_iff_ne.mpr ne, bne_iff_ne.mpr e, Bool.not_false]

/-! ## Rounds 68 to 79 and the feed-forward -/

theorem block_fed (M H : List (BitVec 32)) : fed (compressRounds M H 80) H = block M H := rfl

/-- What a feed-forward does to memory. -/
theorem Fed.mem {ws : List (BitVec 32)} (h : Fed s u ws) (len : ws.length = 5) :
    VG.Frame [stateAt (s.vg.gpr .r8)] s.vg.mem u.vg.mem ∧ digest u.vg.mem (s.vg.gpr .r8) = ws := by
  obtain ⟨f, r⟩ := stored_ok s.vg.mem (s.vg.gpr .r8) ws 5 (by decide)
  rw [h.1]
  refine ⟨f, ?_⟩
  rw [digest, List.map_congr_left fun i hi => r i (List.mem_range.mp hi)]
  match ws, len with
  | [a, b, c, d, e], _ => rfl

theorem again_split : again = (fetch ++ [bin .pshufb .xmm0 .xmm6, next]) ++
    (List.range 3).flatMap (fun j => group (17 + j)) ++ feedAgain := by
  simp only [again, feedAgain, List.append_assoc]

/-- Finish the block in progress while preparing the next. -/
theorem again_run (h : Paused M s (n + 1)) :
    let N := words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)
    ∃ u, Runs again s u ∧ digest u.vg.mem (s.vg.gpr .r8) = block M (digest s.vg.mem (s.vg.gpr .r8)) ∧
      Start N (block M (digest s.vg.mem (s.vg.gpr .r8))) u ∧ Buffers u n ∧ Writes s u.vg.mem ∧
      u.vg.gpr .r9 = s.vg.gpr .r9 + BitVec.ofNat 64 64 ∧ outer u = outer s := by
  intro N
  obtain ⟨m, b⟩ := h
  have input : ∀ q < 4, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * q)) 16 := by
    intro q hq
    obtain ⟨r, hr, hc⟩ := b.input
    refine ⟨r, List.mem_append_left _ hr, ?_⟩
    simp only [Region.Contains] at hc ⊢
    rw [show s.vg.gpr .r9 + BitVec.ofNat 64 (16 * q) - r.base = s.vg.gpr .r9 - r.base + BitVec.ofNat 64 (16 * q) by
      bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le ((s.vg.gpr .r9 - r.base).toNat + 16 * q % 2 ^ 64) (2 ^ 64)
    omega
  obtain ⟨a, run₀, fa, la, ma⟩ := fetch_run ⟨b.table, b.stack, input⟩
  have oa : outer a = outer s := by
    have o := la.other
    simp only [Prod.mk.injEq] at o
    simp only [outer, Prod.mk.injEq, o, la.gpr _ (show Reg.rsp ≠ .r9 by decide), la.gpr _ (show Reg.r8 ≠ .r9 by decide),
      la.gpr _ (show Reg.r10 ≠ .r9 by decide), la.gpr _ (show Reg.r11 ≠ .r9 by decide),
      la.gpr _ (show Reg.r12 ≠ .r9 by decide), la.gpr _ (show Reg.r13 ≠ .r9 by decide),
      la.gpr _ (show Reg.r14 ≠ .r9 by decide), la.gpr _ (show Reg.r15 ≠ .r9 by decide), and_self]
  have ba := b.next oa la.next ma
  have spa : a.vg.gpr .rsp = s.vg.gpr .rsp := la.gpr _ (by decide)
  have r8a : a.vg.gpr .r8 = s.vg.gpr .r8 := la.gpr _ (by decide)
  have wa : Work M (digest s.vg.mem (s.vg.gpr .r8)) a (4 * 17) := by
    obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇⟩ := m.work
    constructor
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₁
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₂
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₃
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₄
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₅
    · exact (congrArg _ (la.gpr _ (by decide))).trans w₆
    · exact fun h => absurd h (by decide)
  have mid : Mid M (digest s.vg.mem (s.vg.gpr .r8)) a a 17 :=
    ⟨wa, by rw [ma, spa]; exact m.ring, ba.table, ba.stack, .refl _ _, rfl⟩
  have all : ∀ n ≤ 3, ∃ z, Runs ((List.range n).flatMap fun j => group (17 + j)) a z ∧
      Mid M (digest s.vg.mem (s.vg.gpr .r8)) a z (17 + n) ∧ Fresh N z n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨a, ⟨[], rfl⟩, mid, fa⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, run, mz, fz⟩ := ih (by omega)
      obtain ⟨c, hc, fc, still, mem⟩ := fz.step (by omega) mz.stack
      have sp : c.vg.gpr .rsp = z.vg.gpr .rsp := congrArg (·.1 .rsp) still
      obtain ⟨d, run', md, xmm, dm⟩ := mz.step (by omega) hc still mem (by
        intro q lo hi lt
        rw [mem, sp, readW_writeW_disj _ _ _ _ _ (quad_apart _ (by omega))]
        exact mz.ring q (by omega) (by omega) lt)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine ⟨d, run.append run', md, by rw [xmm]; exact fc.swapped, by rw [xmm]; exact fc.raw, by rw [xmm]; exact fc.mask,
        by rw [xmm]; exact fc.key, ?_⟩
      rw [dm, md.rsp, ← mz.rsp, ← sp]
      exact fc.ring
  obtain ⟨z, run₁, mz, fz⟩ := all 3 (by decide)
  have oz := outer_of mz.env
  have r8z : z.vg.gpr .r8 = s.vg.gpr .r8 := (congrArg (·.2.2.2.2.2.2.2.1) mz.env).trans r8a
  have dig : digest z.vg.mem (s.vg.gpr .r8) = digest s.vg.mem (s.vg.gpr .r8) := by
    have f := mz.mem
    rw [ma, spa] at f
    exact digest_keep f (by simpa using b.apart)
  have bz := ba.keep oz (congrArg (·.2.2.2.2.2.2.2.2.1) mz.env) (mz.mem.mono (by simp))
  obtain ⟨da, db, dc, dd, de⟩ := Work.done mz.work
  obtain ⟨u, run₂, fd, wd⟩ := feedAgain_run bz.state da db dc dd de
  have fm := fd.mem rfl
  rw [r8z, dig, block_fed] at fm wd
  obtain ⟨frame, state⟩ := fm
  have ou : outer u = outer z := outer_of fd.2.2
  have spu : u.vg.gpr .rsp = z.vg.gpr .rsp := congrArg (·.2.2.2.2.2.2.1) fd.2.2
  have wz : Writes z u.vg.mem := by
    unfold Writes; rw [r8z]; exact frame.mono (by simp)
  have bu := bz.keep ou (congrArg (·.2.2.2.2.2.2.2.2.1) fd.2.2) wz
  obtain ⟨wa, wb, wc, wd, we, wt⟩ := wd
  refine ⟨u, by rw [again_split]; exact (run₀.append run₁).append run₂, state,
    ⟨wa, wb, wc, wd, we, wt, by rw [fd.2.1]; exact fz.swapped, by rw [fd.2.1]; exact fz.raw,
      by rw [fd.2.1]; exact fz.mask, by rw [fd.2.1]; exact fz.key, ?_⟩, bu, ?_, ?_, (ou.trans oz).trans oa⟩
  · intro q hq
    rw [spu, frame.readW (quad_in _ q) (by
      simp only [List.mem_singleton, forall_eq]
      have := bz.apart
      rw [r8z] at this
      exact fun x h₁ h₂ => this x h₂ h₁) (by decide)]
    exact fz.ring q hq
  · have f := mz.mem
    rw [ma, spa] at f
    exact (f.mono (by simp)).trans (frame.mono (by simp))
  · exact ((congrArg (·.2.2.2.2.2.2.2.2.1) fd.2.2).trans (congrArg (·.2.2.2.2.2.2.2.2.1) mz.env)).trans la.next

/-- The rounds and feed-forward of the last block. -/
def close : List Ins := (List.range 3).flatMap (fun j => rounds (17 + j)) ++ feedLast

theorem close_run (h : Paused M s n) :
    ∃ u, Runs close s u ∧ digest u.vg.mem (s.vg.gpr .r8) = block M (digest s.vg.mem (s.vg.gpr .r8)) ∧
      Writes s u.vg.mem ∧ env u = env s := by
  obtain ⟨z, run, wz, mem, ez⟩ := drain_run h.mid
  have r8 : z.vg.gpr .r8 = s.vg.gpr .r8 := congrArg (·.2.2.2.2.2.2.2.1) ez
  obtain ⟨da, db, dc, dd, de⟩ := Work.done wz
  have bz := h.buffers.keep (outer_of ez) (congrArg (·.2.2.2.2.2.2.2.2.1) ez) (by rw [mem]; exact .refl _ _)
  obtain ⟨u, run', fd⟩ := feedLast_run bz.state da db dc dd de
  have fm := fd.mem rfl
  rw [r8, mem, block_fed] at fm
  exact ⟨u, run.append run', fm.2, fm.1.mono (by simp), fd.2.2.trans ez⟩

/-! ## The loop -/

/-- The blocks at `r9`, compressed into the state once the block in progress is. -/
structure Done (M : List (BitVec 32)) (s u : S) (n : Nat) (N : List (BitVec 32)) : Prop where
  state : block N (digest u.vg.mem (s.vg.gpr .r8)) =
    (blocks 64 (memoryBytes s.vg.mem (s.vg.gpr .r9) (64 * n))).foldl rind.spec.sha1.compress
      (block M (digest s.vg.mem (s.vg.gpr .r8)))
  mem : Writes s u.vg.mem
  outer : outer u = outer s

theorem loop_run : ∀ (n : Nat) (M : List (BitVec 32)) (s : S), Paused M s (n + 1) →
    ∃ t u N, Exec I (.loop (.seq (.block again) (.block main)) (.vg .ne)) s t u ∧ Paused N u 0 ∧ Done M s u (n + 1) N
  | n, M, s, h => by
    obtain ⟨a, ⟨t₀, run₀⟩, dig, start, buf, writes, r9, oa⟩ := again_run h
    have ea := oa
    simp only [sha1ssse3.outer, Prod.mk.injEq] at ea
    obtain ⟨-, -, -, -, -, -, sp, r8, -⟩ := ea
    rw [← dig, ← r8] at start
    obtain ⟨c, ⟨t₁, run₁⟩, pc, ec, mc, dc, test⟩ := main_run start buf
    have oc := (outer_of ec).trans oa
    have r8c : c.vg.gpr .r8 = s.vg.gpr .r8 := (congrArg (·.2.2.2.2.2.2.2.1) ec).trans r8
    have r9c : c.vg.gpr .r9 = a.vg.gpr .r9 := congrArg (·.2.2.2.2.2.2.2.2.1) ec
    have spc : c.vg.gpr .rsp = s.vg.gpr .rsp := (congrArg (·.2.2.2.2.2.2.1) ec).trans sp
    rw [sp] at mc
    have wc : Writes s c.vg.mem := writes.trans (mc.mono (by simp))
    have len : (memoryBytes s.vg.mem (s.vg.gpr .r9) 64).length = 64 := by simp [memoryBytes]
    have one : block (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) (digest c.vg.mem (s.vg.gpr .r8)) =
        rind.spec.sha1.compress (block M (digest s.vg.mem (s.vg.gpr .r8))) (memoryBytes s.vg.mem (s.vg.gpr .r9) 64) := by
      rw [r8] at dc
      rw [dc, dig]
      exact block_words _ _ rfl len
    have split := memoryBytes_add s.vg.mem (s.vg.gpr .r9) 64 (64 * n)
    have fold := blocks_step (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)
      (memoryBytes s.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * n)) len
    rw [← split, show 64 + 64 * n = 64 * (n + 1) by omega] at fold
    cases n with
    | zero =>
      refine ⟨_, c, _, .loopExit (.seq (.block run₀) (.block run₁)) (by simpa using test), pc, ?_, wc, oc⟩
      rw [fold, one]
      simp [memoryBytes, blocks]
    | succ n =>
      obtain ⟨t, u, N, run, pu, d⟩ := loop_run n _ c pc
      have state := d.state
      have mem := d.mem
      unfold Writes at mem
      have msg : memoryBytes c.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * (n + 1)) =
          memoryBytes s.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * (n + 1)) :=
        memoryBytes_keep wc (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨h.buffers.inputState.sub_left (rest_sub _ _), h.buffers.inputStack.sub_left (rest_sub _ _)⟩)
      rw [r8c, r9c, r9, msg, one] at state
      rw [r8c, spc] at mem
      refine ⟨_, u, N, .loopNext (.seq (.block run₀) (.block run₁)) (by simpa using test) run, pu, ?_,
        wc.trans mem, d.outer.trans oc⟩
      rw [state, fold, List.foldl_cons]

end rind.x86_64.sha1ssse3
