module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Argon2Avx2Stores
public import Rind.X86_64.Argon2Avx2Rounds
@[expose] public section

open VG VG.X86_64 Rind.X86_64.Argon2Avx2 rind.x86_64.asm
open Rind.Argon2 Rind.Argon2.Avx2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.x86_64.argon2avx2asm

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def saved (z : Argon2Block) (out : Option Argon2Block) (k : Fin 32) :=
  match out with
  | none => load z k
  | some old => load z k ^^^ load old k

def result (x y : Argon2Block) (out : Option Argon2Block) :=
  match out with
  | none => blockG x y
  | some old => low.argon2Xor old (blockG x y)

structure Inputs (s : S) (x y : Argon2Block) (out : Option Argon2Block) : Prop extends Bounds s where
  xBytes : blockAt s.vg.mem (s.vg.gpr .rsi) = load x
  yBytes : blockAt s.vg.mem (s.vg.gpr .rdx) = load y
  oldBytes : ∀ old, out = some old → blockAt s.vg.mem (s.vg.gpr .rdi) = load old
  mode : s.vg.gpr .rcx = if out.isSome then 1 else 0

structure Rows (s : S) (z : Argon2Block) (out : Option Argon2Block) (n : Nat) (t : S) : Prop
    extends At s (8*n) t where
  away : Away s t (s.vg.gpr .rsp) 2048
  done : ∀ k : Fin 32, owner false k < n →
    cell t (s.vg.gpr .rsp) k.val = load (permuted false z) k ∧
    cell t (s.vg.gpr .rsp) (k.val+32) = saved z out k

variable {s t : S} {x y : Argon2Block} {out : Option Argon2Block}

theorem row_step (inp : Inputs s x y out) (n : Nat) (t : S)
    (inv : Rows s (low.argon2Xor x y) out n t) (hn : n < 4) :
    ∃ u tr, Exec I rowBody t tr u ∧ I.eval (.vg .ne) u = some (decide (n+1 < 4)) ∧
      Rows s (low.argon2Xor x y) out (n+1) u := by
  let i : Fin 4 := ⟨n,hn⟩
  let z := low.argon2Xor x y
  have b := inp.toBounds
  obtain ⟨u, get, ⟨a, mem⟩, vals⟩ := fetch_group b false i inv.toAt
  have loaded (j : Slot) : value u j = load z (ix false i j) := by
    let k := ix false i j
    have hx : cell s (s.vg.gpr .rsi) k.val = load x k := congrFun inp.xBytes k
    have hy : cell s (s.vg.gpr .rdx) k.val = load y k := congrFun inp.yBytes k
    simp only [vals, Bool.false_eq_true, ↓reduceIte, z, load_xor]
    rw [inv.away.cell_eq (b.apart .rsi (by decide)) _ (by omega),
      inv.away.cell_eq (b.apart .rdx (by decide)) _ (by omega), hx, hy]
  let w := testMode u
  have aw : At s (pos false i) w :=
    a.keep ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl
  obtain ⟨v, saveRun, av, regs, savePost⟩ := save_group b i aw out.isSome
  have arm : Steps (.ite (.vg .ne) (.block (group (save true))) (.block (group (save false)))) w v := by
    have mode : I.eval (.vg .ne) w = some out.isSome := by
      change some (!(u.vg.gpr .rcx == 0)) = _
      rw [a.regs .rcx (by decide), inp.mode]
      cases out.isSome <;> rfl
    obtain ⟨tr, ex⟩ := saveRun.steps
    cases e : out.isSome <;> rw [e] at mode ex
    · exact ⟨_, .iteF mode ex⟩
    · exact ⟨_, .iteT mode ex⟩
  have initAway : Away s w (s.vg.gpr .rsp) 2048 := by
    intro p hp
    change u.vg.mem p = _
    rw [mem, inv.away p hp]
  have ff (j : Slot) : feed w out.isSome i j = saved z out (ix false i j) := by
    have e : value w j = load z (ix false i j) := loaded j
    cases ho : out with
    | none => exact e
    | some old =>
      have h := inp.oldBytes old ho
      simp only [feed, Option.isSome_some, ↓reduceIte, e, saved, aw.regs .rdi (by decide)]
      rw [initAway.cell_eq (b.apart .rdi (by decide)) _ (by omega)]
      exact congrArg (fun a => load z (ix false i j) ^^^ a) (congrFun h (ix false i j))
  obtain ⟨r, roundRun, ar, rm, post⟩ := rounds b false i av z (fun j => (regs j).trans (loaded j))
  obtain ⟨o, stores, ao, spill⟩ := spill_rows b i ar
  have addRun := advance_step o 256 1024
  have p := (get.append (test_step u)).steps
  obtain ⟨tr, ex⟩ := p.seq (arm.seq (roundRun.steps.seq (stores.append addRun).steps))
  have idx : o.vg.gpr .rax = BitVec.ofNat 64 (256*n) := by
    rw [ao.idx]; simp [pos,i,← Nat.mul_assoc]
  have next := index_next o 256 4 n idx
  have fixed := ao.toFixed.trans (advance_fixed o 256 1024)
  have off : Away s o (s.vg.gpr .rsp) 2048 :=
    ((initAway.trans savePost.away).trans (show Away v r _ _ from fun p _ => congrFun rm p)).trans spill.away
  refine ⟨advance o 256 1024, tr, ex, again o 256 4 n (by decide) hn (by decide) idx,
    ⟨fixed, ?_⟩, off, ?_⟩
  · rw [← Nat.mul_assoc]
    exact next
  intro k hk
  change cell o _ _ = _ ∧ cell o _ _ = _
  have savedCell : cell o (s.vg.gpr .rsp) (k.val+32) = cell v (s.vg.gpr .rsp) (k.val+32) := by
    rw [spill.miss _ (by omega) (by intro j; omega)]
    unfold cell
    rw [rm]
  rw [savedCell]
  by_cases h : owner false k = n
  · obtain ⟨j, rfl⟩ := covered false i k h
    exact ⟨(spill.hit j).trans (post j), (savePost.hit j).trans (ff j)⟩
  · have ne (j : Slot) : k.val ≠ (ix false i j).val := by
      intro e
      exact h ((congrArg (owner false) (Fin.ext e)).trans (own false i j))
    obtain ⟨old, prev⟩ := inv.done k (by omega)
    rw [spill.miss _ (by omega) ne]
    have er : cell r (s.vg.gpr .rsp) k.val = cell v (s.vg.gpr .rsp) k.val := by unfold cell; rw [rm]
    rw [er, savePost.miss _ (by omega) (by intro j; omega),
      savePost.miss _ (by omega) (by intro j; exact fun e => ne j (Nat.add_right_cancel e))]
    change cell u _ _ = _ ∧ cell u _ _ = _
    unfold cell
    rw [mem]
    exact ⟨old, prev⟩

end rind.x86_64.argon2avx2asm

namespace rind.x86_64.argon2avx2asm
open VG VG.X86_64 Rind.X86_64.Argon2Avx2 rind.x86_64.asm
open Rind.Argon2 Rind.Argon2.Avx2 rind.argon2 rind.argon2.low.generic.argon2

structure Columns (s : S) (dst : Argon2Block) (n : Nat) (t : S) : Prop extends At s n t where
  away : Away s t (s.vg.gpr .rdi) 1024
  done : ∀ k : Fin 32, owner true k < n → cell t (s.vg.gpr .rdi) k.val = load dst k

variable {s t : S} {x y : Argon2Block} {out : Option Argon2Block}

theorem column_step (b : Bounds s)
    (ready : ∀ k : Fin 32,
      cell s (s.vg.gpr .rsp) k.val = load (permuted false (low.argon2Xor x y)) k ∧
      cell s (s.vg.gpr .rsp) (k.val+32) = saved (low.argon2Xor x y) out k)
    (n : Nat) (t : S) (inv : Columns s (result x y out) n t) (hn : n < 4) :
    ∃ u tr, Exec I columnBody t tr u ∧ I.eval (.vg .ne) u = some (decide (n+1 < 4)) ∧
      Columns s (result x y out) (n+1) u := by
  let i : Fin 4 := ⟨n, hn⟩
  let z := low.argon2Xor x y
  have stack (j : Nat) (hj : j < 64) : cell t (s.vg.gpr .rsp) j = cell s (s.vg.gpr .rsp) j :=
    inv.away.cell_eq (sep_flip (b.apart .rdi (by decide))) j (by omega)
  obtain ⟨u, get, ⟨a, mem⟩, vals⟩ := fetch_group b true i inv.toAt
  have loaded (j : Slot) : value u j = load (permuted false z) (ix true i j) :=
    (vals j).trans ((stack _ (by omega)).trans (ready _).1)
  obtain ⟨r, roundRun, ar, rm, post⟩ := rounds b true i a (permuted false z) loaded
  obtain ⟨o, stores, ao, writes⟩ := emit_columns b i ar
  obtain ⟨tr, ex⟩ := get.steps.seq (roundRun.steps.seq (stores.append (advance_step o 32 128)).steps)
  have keep : Away s r (s.vg.gpr .rdi) 1024 := by
    intro p hp
    rw [rm, mem, inv.away p hp]
  have idx : o.vg.gpr .rax = BitVec.ofNat 64 (32*n) := ao.idx
  refine ⟨advance o 32 128, tr, ex, again o 32 4 n (by decide) hn (by decide) idx,
    ⟨ao.toFixed.trans (advance_fixed o 32 128), index_next o 32 4 n idx⟩,
    keep.trans writes.away, ?_⟩
  intro k hk
  change cell o _ _ = _
  by_cases h : owner true k = n
  · obtain ⟨j, rfl⟩ := covered true i k h
    rw [writes.hit, output, post,
      keep.cell_eq (sep_flip (b.apart .rdi (by decide))) _ (by omega), (ready _).2]
    exact final_xor x y out _
  · have ne (j : Slot) : k.val ≠ (ix true i j).val := by
      intro e
      exact h ((congrArg (owner true) (Fin.ext e)).trans (own true i j))
    rw [writes.miss _ (by omega) ne]
    unfold cell
    rw [rm, mem]
    exact inv.done k (by omega)

theorem rows_loop (h : Inputs s x y out) :
    ∃ t, Steps (.seq (.block resetIndex) (.loop rowBody (.vg .ne))) s t ∧
      Rows s (low.argon2Xor x y) out 4 t := by
  have inv : Rows s (low.argon2Xor x y) out 0 (zero s) :=
    ⟨⟨zero_fixed _, rfl⟩, fun _ _ => rfl, fun _ hk => by omega⟩
  obtain ⟨t, tr, run, done⟩ := loop_run _ (· < 4) (fun i => decide (i+1 < 4))
    (row_step h) 3 0 (zero s) inv (by intros; omega) (by intros; simp; omega) (by decide)
  exact ⟨t, (reset s).seq ⟨tr, run⟩, done⟩

theorem columns_loop (b : Bounds s) (h : Rows s (low.argon2Xor x y) out 4 t) :
    ∃ u, Steps (.seq (.block resetIndex) (.loop columnBody (.vg .ne))) t u ∧
      Columns t (result x y out) 4 u := by
  have sp := h.regs .rsp (by decide)
  have di := h.regs .rdi (by decide)
  have bounds : Bounds t := by
    refine ⟨by rw [sp,h.wr]; exact b.stack, by rw [di,h.wr]; exact b.dest, ?_, ?_, ?_,
      h.m24.trans b.m24, h.m16.trans b.m16⟩
    · intro r hr
      rw [h.rd, h.regs r (by simp at hr; rcases hr with rfl|rfl <;> decide)]
      exact b.inputs r hr
    · intro r hr
      rw [h.regs r (by simp at hr; rcases hr with rfl|rfl|rfl <;> decide)]
      exact b.align r hr
    · intro r hr
      rw [sp, h.regs r (by simp at hr; rcases hr with rfl|rfl|rfl <;> decide)]
      exact b.apart r hr
  have inv : Columns t (result x y out) 0 (zero t) :=
    ⟨⟨zero_fixed _, rfl⟩, fun _ _ => rfl, fun _ hk => by omega⟩
  have step := column_step (x := x) (y := y) (out := out) bounds (fun k => by
    rw [sp]
    exact h.done k (by simp [owner]; omega))
  obtain ⟨u, tr, run, done⟩ := loop_run _ (· < 4) (fun i => decide (i+1 < 4))
    step 3 0 (zero t) inv (by intros; omega) (by intros; simp; omega) (by decide)
  exact ⟨u, (reset t).seq ⟨tr, run⟩, done⟩

end rind.x86_64.argon2avx2asm
