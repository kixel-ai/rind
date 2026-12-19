module
public import Rind.X86_64.Sha2Block
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # The positive-count outer loop, including its last comparison -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

namespace rind.x86_64.sha2asm

def cursor (p : Path) (a : Addr) (i : Nat) := a + BitVec.ofNat 64 (16*p.bytes*i)

def fixed (s : S) := (s.vg.gpr .rsp, s.vg.rd, s.vg.wr, s.vg.syms, s.lo)

/-- Exactly the state the next iteration can observe from its predecessors. -/
structure At (p : Path) (s : S) (a : Addr) (i : Nat) (u : S) : Prop where
  env : fixed u = fixed s
  msg : u.vg.gpr .rsi = cursor p (s.vg.gpr .rsi) i
  mem : VG.Frame (changes p (s.vg.gpr .rsp) a) s.vg.mem u.vg.mem
  masks : MaskRegs p u

structure LoopInput (p : Path) (xs : List (Block p)) (H : Block p) (s : S) (a stop : Addr) : Prop where
  bound : (s.vg.gpr .rsi).toNat + 16*p.bytes*xs.length = stop.toNat
  regs : working (8*p.bytes) s 0 = H
  state : snapshot (8*p.bytes) s.vg.mem a = H
  sep : (stateRegion a (8*p.bytes)).Disjoint (ring p (s.vg.gpr .rsp))
  masks : MaskRegs p s
  ready : ∀ i (hi : i < xs.length) u, At p s a i u → Data p xs[i] u ∧ FeedData p u a stop

structure LoopOutput (p : Path) (H : Block p) (s u : S) (a : Addr) : Prop where
  state : snapshot (8*p.bytes) u.vg.mem a = H
  env : fixed u = fixed s
  mem : VG.Frame (changes p (s.vg.gpr .rsp) a) s.vg.mem u.vg.mem

variable {p : Path} {s u v : S} {a stop : Addr} {M H : Block p} {xs : List (Block p)}

theorem LoopInput.head (h : LoopInput p (M :: xs) H s a stop) : BlockInput p M H s a stop := by
  obtain ⟨d, f⟩ := h.ready 0 (by simp) s ⟨rfl, by simp [cursor], VG.Frame.refl _ _, h.masks⟩
  exact ⟨d, h.regs, h.state, h.sep, f⟩

theorem BlockOutput.env (b : BlockOutput p H s u a stop) : fixed u = fixed s := by
  rw [fixed, b.stack, b.rd, b.wr, b.sym, b.lo]; rfl

theorem LoopInput.step (h : LoopInput p (M :: xs) H s a stop)
    (b : BlockOutput p (compress p H M) s u a stop) :
    LoopInput p xs (compress p H M) u a stop ∧ I.eval (.vg .b) u = some (decide (xs ≠ [])) := by
  have bound := h.bound
  rw [List.length_cons, Nat.mul_succ] at bound
  have next : (advance p (s.vg.gpr .rsi)).toNat + 16*p.bytes*xs.length = stop.toNat := by
    rw [advance, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 16*p.bytes < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨by rw [b.next]; exact next, b.regs, b.state, by rw [b.stack]; exact h.sep, b.masks, ?_⟩, ?_⟩
  · intro i hi v hv
    apply h.ready (i+1) (by simp [hi]) v
    have fm := hv.mem
    rw [b.stack] at fm
    refine ⟨hv.env.trans b.env, ?_, b.frame.trans fm, hv.masks⟩
    rw [hv.msg, b.next, cursor, advance, cursor, Nat.mul_succ, Nat.add_comm (16*p.bytes*i),
      BitVec.ofNat_add, BitVec.add_assoc]
  · rw [b.test]
    have pos : 0 < 16*p.bytes := by cases p <;> decide
    cases xs with
    | nil => simp at next; simp [next]
    | cons x xs =>
      rw [List.length_cons, Nat.mul_succ] at next
      rw [decide_eq_true (by omega)]
      simp

theorem input_agree {s' : S} (sp : s.vg.gpr .rsp = s'.vg.gpr .rsp)
    (si : s.vg.gpr .rsi = s'.vg.gpr .rsi) (sym : s.vg.syms p.name = s'.vg.syms p.name) :
    taint.Agree [p.name] input s s' := by
  apply taint.Agree.of_agreeV _ rfl
  refine ⟨?_, by simp [input], by simp [input], by simpa using sym⟩
  intro r hr
  cases r <;> first | exact sp | exact si | contradiction

theorem BlockOutput.agree {s' u' : S} {H' : Block p} (b : BlockOutput p H s u a stop)
    (b' : BlockOutput p H' s' u' a stop) (ha : taint.Agree [p.name] input s s') :
    taint.Agree [p.name] input u u' := by
  apply input_agree
  · rw [b.stack, b'.stack, ha.1.1 .rsp (by decide)]
  · rw [b.next, b'.next, ha.1.1 .rsi (by decide)]
  · rw [b.sym, b'.sym, ha.1.2.2.2 p.name (by simp)]

def outer (p : Path) : Prog I := .loop (block p) (.vg .b)

/-- Run two executions in lockstep. Their only shared data are public addresses and length. -/
theorem outer_run {xs' : List (Block p)} {H' : Block p} {s' : S}
    (h : LoopInput p xs H s a stop) (h' : LoopInput p xs' H' s' a stop)
    (hn : xs ≠ []) (hl : xs.length = xs'.length) (ha : taint.Agree [p.name] input s s') :
    ∃ t u u', Exec I (outer p) s t u ∧ Exec I (outer p) s' t u' ∧
      LoopOutput p (xs.foldl (compress p) H) s u a ∧ LoopOutput p (xs'.foldl (compress p) H') s' u' a := by
  induction xs generalizing xs' H H' s s' with
  | nil => contradiction
  | cons m xs ih =>
    cases xs' with
    | nil => simp at hl
    | cons m' xs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      obtain ⟨t, u, e, b, _⟩ := block_run h.head
      obtain ⟨t', u', e', b', _⟩ := block_run h'.head
      obtain rfl := block_trace h.head h'.head ha e e'
      obtain ⟨d, test⟩ := h.step b
      obtain ⟨d', test'⟩ := h'.step b'
      by_cases empty : xs = []
      · subst xs
        have : xs' = [] := List.length_eq_zero_iff.mp hl.symm
        subst xs'
        exact ⟨_, u, u', .loopExit e test, .loopExit e' test', ⟨b.state, b.env, b.frame⟩,
          ⟨b'.state, b'.env, b'.frame⟩⟩
      have ne : xs' ≠ [] := by simpa [← List.length_eq_zero_iff, ← hl] using empty
      rw [decide_eq_true empty] at test
      rw [decide_eq_true ne] at test'
      obtain ⟨_, v, v', ev, ev', o, o'⟩ := ih d d' empty hl (b.agree b' ha)
      have f := o.mem
      have f' := o'.mem
      rw [b.stack] at f
      rw [b'.stack] at f'
      exact ⟨_, v, v', .loopNext e test ev, .loopNext e' test' ev',
        ⟨o.state, o.env.trans b.env, b.frame.trans f⟩, ⟨o'.state, o'.env.trans b'.env, b'.frame.trans f'⟩⟩

end rind.x86_64.sha2asm
