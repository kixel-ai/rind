module

public import VerifiedGarbage.Proof.Framework.AArch64.LaneTaint
public import VerifiedGarbage.Proof.Framework.AArch64.TaintSym
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# AArch64 taint tracking with public lanes and the addresses of statics

`LaneTaint.taint` for code that keeps a public value in a lane while it runs vector code: a write of a vector register makes only that register
secret, not all of them. As in `taintS`, the addresses of the statics `L` are public.
-/

@[expose] public section

namespace VG.AArch64.LaneSymTaint

open VG.AArch64
open VG.AArch64.LaneTaint (T Part Step AgreeV both setV ordinary)

/-- The public registers, the public lanes, and the statics of `L` at the same addresses. -/
def Agree (L : List String) (τ : T) (s₁ s₂ : State) : Prop := LaneTaint.Agree τ s₁ s₂ ∧ ∀ n ∈ L, s₁.syms n = s₂.syms n

theorem agree_ofRegs {L : List String} {rs : List Reg} {s₁ s₂ : State} (h : Taint.AgreeS L (Taint.ofRegs rs) s₁ s₂) :
    Agree L (LaneTaint.ofRegs rs) s₁ s₂ :=
  ⟨⟨h.1, fun b v hv => by cases b <;> exact absurd hv (RegSet.not_mem_empty v)⟩, h.2⟩

/-- An instruction that does to the general-purpose registers what `s` does, and makes `d` secret. -/
def wr (s : Taint.Step) (d : VReg) : Step :=
  ⟨fun g q => match q with
    | (lo, hi) => Taint.forceO (s.run g) fun g' => (setV lo d false).force fun lo' => (setV hi d false).force fun hi' =>
      some (@Prod.mk (RegSet Reg) (RegSet VReg × RegSet VReg) g' (@Prod.mk (RegSet VReg) (RegSet VReg) lo' hi'))⟩

/-- The step of a vector operation. -/
def vopFn : VOp → Step
  | .dup a d n => LaneTaint.vopFn (.dup a d n)
  | .ins .d2 d k n => LaneTaint.vopFn (.ins .d2 d k n)
  | op => wr ⟨some⟩ op.dst

/-- `vopFn`, with its cases closed (`inline_match%`). -/
def vopFnK : VOp → Step := inline_match% vopFn LaneTaint.vopFn VOp.dst

/-- The step, as a function of the instruction first. -/
def stepFn : Instr → List String → Step
  | .adrSym d n => fun L => ⟨fun g q => (Taint.set g d (decide (n ∈ L))).force fun g' => some (@Prod.mk (RegSet Reg) (RegSet VReg × RegSet VReg) g' q)⟩
  | .vop op => fun _ => vopFnK op
  | .umov sz d n k => fun _ => LaneTaint.umovFn d n k sz
  | .ldrqTbl t n off name ws => fun _ => LaneTaint.stepFn (.ldrqTbl t n off name ws)
  | .ldrq t n off => fun _ => wr (Taint.stepFn (.ldrq t n off)) t
  | .ldpq t u n off => fun _ => ordinary (Taint.stepFn (.ldpq t u n off)) false
  | i => fun _ => ordinary (Taint.stepFn i) true

/-- `stepFn`, with its cases closed (`inline_match%`). -/
def stepFnK : Instr → List String → Step := inline_match% stepFn Taint.stepFn LaneTaint.stepFn

def step (L : List String) (τ : T) (i : Instr) : Option T :=
  match τ with
  | (g, q) => (stepFnK i L).run g q

theorem vopFnK_eq (op : VOp) : vopFnK op = vopFn op := by
  cases op <;> first | rfl | (rename_i a _ _ _; cases a <;> rfl)

theorem stepFnK_eq (i : Instr) : stepFnK i = stepFn i := by cases i <;> rfl

/-- A write of `d` alone. -/
theorem wr_sound {τ τ' : T} {i : Instr} {d : VReg} {s : Taint.Step} {s₁ s₂ s₁' s₂' : State} (hr : ∀ g, s.run g = Taint.step g i)
    (hd : ∀ v, v ≠ d → vclobbers i v = false) (h : LaneTaint.Agree τ s₁ s₂) (hs : (wr s d).run τ.1 τ.2 = some τ') (e₁ : exec i s₁ = some s₁')
    (e₂ : exec i s₂ = some s₂') : addrs i s₁ = addrs i s₂ ∧ LaneTaint.Agree τ' s₁' s₂' := by
  obtain ⟨g, lo, hi⟩ := τ
  simp only [wr, hr, Taint.forceO_eq, RegSet.force_eq, Option.bind_eq_some_iff, Option.some.injEq] at hs
  obtain ⟨g', hg, rfl⟩ := hs
  obtain ⟨a, b⟩ := Taint.step_sound h.1 hg e₁ e₂
  exact ⟨a, b, RTaintL.agreeV_other h.2 (fun v hv => exec_vec (hd v hv) e₁) (fun v hv => exec_vec (hd v hv) e₂)⟩

/-- A step `LaneTaint.step` has. -/
theorem lane_sound {τ τ' : T} {i : Instr} {f : Step} {s₁ s₂ s₁' s₂' : State} (hf : f = LaneTaint.stepFn i)
    (h : LaneTaint.Agree τ s₁ s₂) (hs : f.run τ.1 τ.2 = some τ') (e₁ : exec i s₁ = some s₁')
    (e₂ : exec i s₂ = some s₂') : addrs i s₁ = addrs i s₂ ∧ LaneTaint.Agree τ' s₁' s₂' := by
  refine LaneTaint.step_sound (q := τ) h ?_ e₁ e₂
  rw [← LaneTaint.stepK_eq, ← hs, hf, ← LaneTaint.stepFnK_eq]
  rfl

theorem step_sound' {L : List String} {τ τ' : T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (h : Agree L τ s₁ s₂) (hs : step L τ i = some τ')
    (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') : addrs i s₁ = addrs i s₂ ∧ LaneTaint.Agree τ' s₁' s₂' := by
  replace hs : (stepFn i L).run τ.1 τ.2 = some τ' := by rw [← stepFnK_eq]; exact hs
  cases i with
  | adrSym d n =>
    cases hs
    simp only [reduceExec, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    exact ⟨rfl, h.1.1.write .x d fun hp => h.2 n (of_decide_eq_true hp), h.1.2⟩
  | vop op =>
    have o : ∀ v, v ≠ op.dst → vclobbers (.vop op) v = false := fun v hv => by
      simp only [vclobbers, vdstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun e => hv e.symm
    replace hs : (vopFn op).run τ.1 τ.2 = some τ' := by rw [← vopFnK_eq]; exact hs
    cases op with
    | dup a d n => exact lane_sound (LaneTaint.vopFnK_eq (.dup a d n)).symm h.1 hs e₁ e₂
    | ins a d k n =>
      cases a <;> first
        | exact wr_sound (fun _ => rfl) o h.1 hs e₁ e₂
        | exact lane_sound (LaneTaint.vopFnK_eq (.ins .d2 d k n)).symm h.1 hs e₁ e₂
    | _ => exact wr_sound (fun _ => rfl) o h.1 hs e₁ e₂
  | ldrq t n off =>
    exact wr_sound (fun _ => rfl) (fun v hv => by
      simp only [vclobbers, vdstOf, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; exact fun e => hv e.symm) h.1 hs e₁ e₂
  | _ => exact lane_sound rfl h.1 hs e₁ e₂

end VG.AArch64.LaneSymTaint

namespace VG.AArch64

open LaneSymTaint LaneTaint in
/-- Taint tracking for AArch64 code that addresses the statics `L` and keeps public values in lanes. -/
def taintLS (L : List String) : VG.Taint isa where
  T := LaneTaint.T
  Agree := LaneSymTaint.Agree L
  step := LaneSymTaint.step L
  step_sound h hs e₁ e₂ :=
    ⟨(step_sound' h hs e₁ e₂).1, (step_sound' h hs e₁ e₂).2, fun n hn => by rw [exec_syms e₁, exec_syms e₂]; exact h.2 n hn⟩
  condPub := LaneTaint.taint.condPub
  cond_sound h := LaneTaint.taint.cond_sound h.1
  meet := LaneTaint.taint.meet
  meet_left h := ⟨LaneTaint.taint.meet_left h.1, h.2⟩
  meet_right h := ⟨LaneTaint.taint.meet_right h.1, h.2⟩
  le := LaneTaint.taint.le
  le_sound hle h := ⟨LaneTaint.taint.le_sound hle h.1, h.2⟩
  call := LaneTaint.taint.call
  call_sound h hs e₁ e₂ := by
    obtain ⟨a, b⟩ := LaneTaint.taint.call_sound h.1 hs e₁ e₂
    simp only [isa, AArch64.call, Option.some.injEq] at e₁ e₂
    subst e₁ e₂
    exact ⟨a, b, h.2⟩
  ret := LaneTaint.taint.ret
  ret_sound h hs e₁ e₂ := by
    obtain ⟨a, b⟩ := LaneTaint.taint.ret_sound h.1 hs e₁ e₂
    simp only [isa, AArch64.ret] at e₁ e₂
    split at e₁ <;> [skip; cases e₁]
    split at e₂ <;> [skip; cases e₂]
    cases e₁; cases e₂
    exact ⟨a, b, h.2⟩
  push := LaneTaint.taint.push
  push_sound h hs e₁ e₂ := by
    obtain ⟨a, b⟩ := LaneTaint.taint.push_sound h.1 hs e₁ e₂
    exact ⟨a, b, fun n hn => by rw [push_syms e₁, push_syms e₂]; exact h.2 n hn⟩
  pop := LaneTaint.taint.pop
  pop_sound h hs e₁ e₂ := by
    obtain ⟨a, b⟩ := LaneTaint.taint.pop_sound h.1 hs e₁ e₂
    exact ⟨a, b, fun n hn => by rw [pop_syms e₁, pop_syms e₂]; exact h.2 n hn⟩

kernel_fn fun (L : List String) => VG.Taint.check (taintLS L)

end VG.AArch64
