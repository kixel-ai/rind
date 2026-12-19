module

public import VerifiedGarbage.Proof.Framework.AArch64.ResidueWin
public import VerifiedGarbage.Proof.Framework.AArch64.Depth
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratch
public import VerifiedGarbage.Proof.Framework.AArch64.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.AArch64.ResidueCT
import VerifiedGarbage.Proof.Framework.AArch64.ResidueTaint
import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.Framework.AArch64.Inline
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Cold
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.CodeOnce
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-!
# Returning without secret residue, whatever the code leaves (AArch64)

`Scrub.noResidue_scrubAll`: code verified against its contract, whose
frames stay within the `W` bytes below the stack pointer, that writes no
PSTATE.DIT and calls nothing indirectly, followed by `scrubAll W rb`, which
clears every register the calling convention does not preserve but the
result's `rb` bits of `x0`, the flags and the high halves of `v8`–`v15`, and
zeroes those `W` bytes, returns without secret residue. It needs no analysis
of the code: the registers it clears hold constants, those the calling
convention preserves are what they were on entry (`abiPreserved`), the memory
the code may change outside the buffers is within those `W` bytes
(`Exec.frameSp`), which the clearing zeroes, and the two runs end with the
same unknowns, since their traces are the same (`Exec.unknowns_agree`). So it
serves code generic over the implementations of the functions it calls,
whose code is not known.

An `alloc` takes less than 4096 bytes, so `scrubAll` zeroes less than 4096;
`scrubAllL` zeroes up to 8160 in two frames, which end as one would
(`Scrub.tailL_run`). The theorems are stated for any tail that zeroes the `W`
bytes (`TailOk`, `noResidue_scrubAllT` and `Verified.scrubAllT`).
-/

@[expose] public section

namespace VG.AArch64.Scrub

open VG.AArch64 VG.AArch64.Residue VG.Impl.Scrub.AArch64

/-! ## The unknowns of two runs along the same trace -/

/-- `c` calls nothing indirectly. -/
def noIcall : Prog isa → Bool
  | .block _ => true
  | .seq a b => noIcall a && noIcall b
  | .ite _ t e => noIcall t && noIcall e
  | .loop b _ => noIcall b
  | .call _ b => noIcall b
  | .frame _ b _ => noIcall b
  | .icall .. => false

/-- The functions `c` may call indirectly. -/
def inames : Prog isa → List String
  | .block _ => []
  | .seq a b => inames a ++ inames b
  | .ite _ t e => inames t ++ inames e
  | .loop b _ => inames b
  | .call _ b => inames b
  | .frame _ b _ => inames b
  | .icall _ n b nx => n :: inames b ++ inames nx

theorem inames_of_noIcall : ∀ {c : Prog isa}, noIcall c = true → inames c = []
  | .block _, _ => rfl
  | .seq a b, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [inames, inames_of_noIcall h.1, inames_of_noIcall h.2, List.append_nil]
  | .ite _ t e, h => by
    simp only [noIcall, Bool.and_eq_true] at h
    simp only [inames, inames_of_noIcall h.1, inames_of_noIcall h.2, List.append_nil]
  | .loop b _, h => by simp only [noIcall] at h; simp only [inames, inames_of_noIcall h]
  | .call _ b, h => by simp only [noIcall] at h; simp only [inames, inames_of_noIcall h]
  | .frame _ b _, h => by simp only [noIcall] at h; simp only [inames, inames_of_noIcall h]
  | .icall .., h => by simp only [noIcall, Bool.false_eq_true] at h

theorem execBlock_unknowns : ∀ {is : List Instr} {s₁ s₂ a b : State} {t₁ t₂ : List Leak},
    execBlock isa is s₁ = some (a, t₁) → execBlock isa is s₂ = some (b, t₂) →
      t₁.length = t₂.length ∧ a.unknowns = s₁.unknowns ∧ b.unknowns = s₂.unknowns
  | [], _, _, _, _, _, _, h₁, h₂ => by
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁; obtain ⟨rfl, rfl⟩ := h₂; exact ⟨rfl, rfl, rfl⟩
  | i :: is, s₁, s₂, a, b, t₁, t₂, h₁, h₂ => by
    simp only [execBlock] at h₁ h₂
    cases e₁ : exec i s₁ with
    | none => simp only [e₁] at h₁; cases h₁
    | some u₁ =>
      cases e₂ : exec i s₂ with
      | none => simp only [e₂] at h₂; cases h₂
      | some u₂ =>
        simp only [isa, e₁, e₂] at h₁ h₂
        obtain ⟨p₁, hp₁, hq₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨p₂, hp₂, hq₂⟩ := Option.map_eq_some_iff.mp h₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq₂
        obtain ⟨hl, ha, hb⟩ := execBlock_unknowns (s₁ := u₁) (s₂ := u₂) (by rw [hp₁]) (by rw [hp₂])
        refine ⟨?_, ha.trans (RTaint.exec_ud e₁).1, hb.trans (RTaint.exec_ud e₂).1⟩
        simp only [List.length_append, List.length_map, hl, RTaintCT.addrs_length i s₁ s₂]

theorem push_unknowns {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) : s₁.unknowns = s.unknowns := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h <;> split at h <;> cases h <;> rfl

/-- The unknowns a frame's release uses. -/
def popK : Instr → Nat
  | .pop _ => 4
  | .free b => b / 4
  | _ => 0

theorem pop_unknowns {j : Instr} {s₁ s₂ s' : State} (h : isa.pop j s₁ s₂ = some s') :
    s'.unknowns = fun n => s₂.unknowns (n + popK j) := by
  cases j <;> simp only [isa, pop, reduceCtorEq] at h <;> split at h <;> cases h <;> rfl

theorem call_unknowns {s s₁ : State} (h : isa.call s = some s₁) :
    s₁.unknowns = fun n => s.unknowns (n + 4) := by
  simp only [isa, call, Option.some.injEq] at h; subst h; rfl

theorem ret_unknowns {s₁ s₂ s' : State} (h : isa.ret s₁ s₂ = some s') : s'.unknowns = s₂.unknowns := by
  simp only [isa, ret] at h; split at h <;> cases h; rfl

theorem push_syms {i : Instr} {s s₁ : State} (h : isa.push i s = some s₁) : s₁.syms = s.syms := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h <;> split at h <;> cases h <;> rfl

theorem call_syms {s s₁ : State} (h : isa.call s = some s₁) : s₁.syms = s.syms := by
  simp only [isa, call, Option.some.injEq] at h; subst h; rfl

/-- The trace of an indirect call: the addresses its instruction reads, then
the address it calls. -/
theorem icall_trace {i : Instr} {n : String} {b nx : Prog isa} {s s' : State} {t : List Leak}
    (e : Exec isa (.icall i n b nx) s t s') :
    ∃ a rest, isa.icall i s = some a ∧ t = (isa.addrs i s).map .addr ++ .addr a :: rest := by
  generalize hc : (Code.icall i n b nx : Prog isa) = c at e
  induction e generalizing n b nx with
  | icall h₁ _ _ _ => cases hc; exact ⟨_, _, h₁, rfl⟩
  | icallNext _ _ _ ih => cases hc; exact ih rfl
  | _ => cases hc

theorem branch_ne {r₁ r₂ : List Leak} : Leak.branch true :: r₁ ≠ Leak.branch false :: r₂ := by
  intro h; cases h

/-- Two runs of code from the same unknowns, whose functions called
indirectly have the same addresses (`inames`), one of whose traces is a
prefix of the other's continued, have the same trace and end with the same
unknowns: each call and each frame's release uses a number of unknowns its
instruction fixes, and the trace says which way each branch went and which
function each indirect call called. -/
theorem Exec.unknowns_agreeS {c : Prog isa} {s₁ s₁' : State} {t₁ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') :
    ∀ {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak), Exec isa c s₂ t₂ s₂' →
      (∀ n ∈ inames c, s₁.syms n = s₂.syms n) → s₁.unknowns = s₂.unknowns → t₁ ++ r₁ = t₂ ++ r₂ → t₁ = t₂ ∧ s₁'.unknowns = s₂'.unknowns := by
  induction e₁ with
  | block h₁ =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | block h₂ =>
      obtain ⟨hl, ha, hb⟩ := execBlock_unknowns h₁ h₂
      exact ⟨(List.append_inj ht hl).1, ha.trans (hu.trans hb.symm)⟩
  | seq x₁ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    simp only [inames, List.mem_append] at hf
    cases e₂ with
    | seq a₂ b₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu'⟩ := ih₁ _ _ a₂ (fun n hn => hf n (.inl hn)) hu ht
      obtain ⟨rfl, hu''⟩ := ih₂ _ _ b₂
        (fun n hn => by rw [Exec.syms x₁, Exec.syms a₂]; exact hf n (.inr hn)) hu' (List.append_cancel_left ht)
      exact ⟨rfl, hu''⟩
  | iteT _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | iteT _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, hu'⟩ := ih _ _ a₂ (fun n hn => hf n (List.mem_append_left _ hn)) hu ht
      exact ⟨rfl, hu'⟩
    | iteF _ _ => exact absurd ht branch_ne
  | iteF _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | iteT _ _ => exact absurd ht.symm branch_ne
    | iteF _ a₂ =>
      simp only [List.cons_append, List.cons.injEq, true_and] at ht
      obtain ⟨rfl, hu'⟩ := ih _ _ a₂ (fun n hn => hf n (List.mem_append_right _ hn)) hu ht
      exact ⟨rfl, hu'⟩
  | loopExit _ _ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu'⟩ := ih ([.branch false] ++ r₁) ([.branch false] ++ r₂) b₂ hf hu ht
      exact ⟨rfl, hu'⟩
    | loopNext b₂ _ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, -⟩ := ih _ _ b₂ hf hu ht
      exact absurd (List.append_cancel_left ht).symm branch_ne
  | loopNext x₁ _ _ ih₁ ih₂ =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | loopExit b₂ _ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, -⟩ := ih₁ _ _ b₂ hf hu ht
      exact absurd (List.append_cancel_left ht) branch_ne
    | loopNext b₂ _ n₂ =>
      rw [List.append_assoc, List.append_assoc] at ht
      obtain ⟨rfl, hu'⟩ := ih₁ _ _ b₂ hf hu ht
      have ht' := List.append_cancel_left ht
      simp only [List.cons_append, List.cons.injEq, true_and] at ht'
      obtain ⟨rfl, hu''⟩ := ih₂ _ _ n₂ (by rw [Exec.syms x₁, Exec.syms b₂]; exact hf) hu' ht'
      exact ⟨rfl, hu''⟩
  | call hc₁ _ hr ih =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | call hc₂ b₂ hr₂ =>
      simp only [List.map_nil, List.nil_append, List.append_nil] at ht ⊢
      obtain ⟨rfl, hu'⟩ := ih _ _ b₂ (by rw [call_syms hc₁, call_syms hc₂]; exact hf)
        (by rw [call_unknowns hc₁, call_unknowns hc₂, hu]) ht
      exact ⟨rfl, by rw [ret_unknowns hr, ret_unknowns hr₂, hu']⟩
  | @frame i j _ s₀ _ s₂ _ _ hp _ hq ih =>
    intro s₀' _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | @frame _ _ _ _ _ s₂' _ _ hp₂ b₂ hq₂ =>
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      obtain ⟨rfl, hu'⟩ := ih _ _ b₂ (by rw [push_syms hp, push_syms hp₂]; exact hf)
        (by rw [push_unknowns hp, push_unknowns hp₂, hu]) ht'
      have hl' : (List.map Leak.addr (isa.addrs j s₂)).length = (List.map Leak.addr (isa.addrs j s₂')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length j s₂ s₂'
      have h₃ := (List.append_inj (List.append_cancel_left ht') hl').1
      refine ⟨by rw [h₀, h₃], ?_⟩
      rw [pop_unknowns hq, pop_unknowns hq₂, hu']
  | @icall i _ _ _ s₀ _ s₂ _ _ hi₁ hc₁ _ hr₁ ih =>
    intro s₀' _ _ r₁ r₂ e₂ hf hu ht
    have hn := hf _ (List.mem_cons_self ..)
    cases e₂ with
    | @icall _ _ _ _ _ _ s₂' _ _ hi₂ hc₂ x₂ hr₂ =>
      simp only [List.append_assoc, List.cons_append] at ht
      have hl : (List.map Leak.addr (isa.addrs i s₀)).length = (List.map Leak.addr (isa.addrs i s₀')).length := by
        simp only [List.length_map]; exact RTaintCT.addrs_length i s₀ s₀'
      obtain ⟨h₀, ht'⟩ := List.append_inj ht hl
      simp only [List.cons.injEq] at ht'
      obtain ⟨ha, ht'⟩ := ht'
      simp only [List.map_nil, List.nil_append, List.append_nil] at ht' ⊢
      obtain ⟨rfl, hu'⟩ := ih _ _ x₂ (fun m hm => by
        rw [call_syms hc₁, call_syms hc₂]; exact hf m (by simp [inames, hm]))
        (by rw [call_unknowns hc₁, call_unknowns hc₂, hu]) ht'
      refine ⟨by rw [h₀, ha], ?_⟩
      rw [ret_unknowns hr₁, ret_unknowns hr₂, hu']
    | icallNext hi₂ hne₂ x₂ =>
      exfalso
      obtain ⟨a₂, rest, hi₂', ht₂⟩ := icall_trace x₂
      rw [hi₂] at hi₂'; cases hi₂'
      rw [ht₂] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₂
      rw [← ht.1]; exact hn
  | icallNext hi₁ hne₁ x₁ ih =>
    intro _ _ _ r₁ r₂ e₂ hf hu ht
    cases e₂ with
    | icallNext hi₂ hne₂ x₂ =>
      exact ih _ _ x₂ (fun m hm => hf m (List.mem_cons_of_mem _ (List.mem_append_right _ hm))) hu ht
    | icall hi₂ hc₂ x₂ hr₂ =>
      exfalso
      obtain ⟨a₁, rest, hi₁', ht₁⟩ := icall_trace x₁
      rw [hi₁] at hi₁'; cases hi₁'
      rw [ht₁] at ht
      simp only [List.append_assoc, List.cons_append] at ht
      obtain ⟨-, ht⟩ := List.append_inj ht (by simp only [List.length_map]; exact RTaintCT.addrs_length _ _ _)
      simp only [List.cons.injEq, Leak.addr.injEq] at ht
      apply hne₁
      rw [ht.1]; exact (hf _ (List.mem_cons_self ..)).symm

theorem Exec.unknowns_agree {c : Prog isa} (hc : noIcall c = true) {s₁ s₁' : State} {t₁ : List Leak}
    (e₁ : Exec isa c s₁ t₁ s₁') {s₂ s₂' : State} {t₂ : List Leak} (r₁ r₂ : List Leak)
    (e₂ : Exec isa c s₂ t₂ s₂') (hu : s₁.unknowns = s₂.unknowns) (ht : t₁ ++ r₁ = t₂ ++ r₂) :
    t₁ = t₂ ∧ s₁'.unknowns = s₂'.unknowns :=
  Exec.unknowns_agreeS e₁ r₁ r₂ e₂ (by rw [inames_of_noIcall hc]; simp) hu ht

/-! ## What the clearing leaves -/

theorem movzs_run : ∀ (rs : List Reg) (u : State),
    execBlock isa (rs.map fun r => .movz .x r 0 0) u =
      some ({ u with gpr := fun q => if q ∈ rs then 0 else u.gpr q }, [])
  | [], u => by
    simp only [List.map_nil, execBlock, List.not_mem_nil, ↓reduceIte]
  | r :: rs, u => by
    simp only [List.map_cons, execBlock, isa, reduceExec, show 16 * 0 < Size.x.bits by decide, ↓reduceIte]
    rw [movzs_run rs]
    simp only [addrs, List.map_nil, List.nil_append, Option.map_some, State.write, List.mem_cons,
      Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    funext q
    by_cases h : q ∈ rs
    · simp [h]
    · by_cases hq : q = r
      · subst hq; simp
      · simp [h, hq]

theorem movis_run : ∀ (vs : List VReg) (u : State),
    execBlock isa (vs.map fun v => .vop (.movi0 v)) u =
      some ({ u with v := fun w => if w ∈ vs then 0 else u.v w }, [])
  | [], u => by
    simp only [List.map_nil, execBlock, List.not_mem_nil, ↓reduceIte]
  | v :: vs, u => by
    simp only [List.map_cons, execBlock, isa, reduceExec, VOp.eval, Option.map_some]
    rw [movis_run vs]
    simp only [addrs, List.map_nil, List.nil_append, Option.map_some, State.setV, List.mem_cons,
      Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    funext w
    by_cases h : w ∈ vs
    · simp [h]
    · by_cases hw : w = v
      · subst hw; simp
      · simp [h, hw]

theorem setLane_twice (x : BitVec 128) (z : BitVec 64) :
    setLane (setLane x 64 1 z) 64 1 z = setLane x 64 1 z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [setLane, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and]
  cases (x.getLsbD i) <;> cases (((BitVec.allOnes 64).setWidth 128 <<< (64 * 1)).getLsbD i) <;>
    cases ((z.setWidth 128 <<< (64 * 1)).getLsbD i) <;> rfl

theorem inss_run (z : Reg) : ∀ (vs : List VReg) (u : State),
    execBlock isa (vs.map fun v => .vop (.ins .d2 v 1 z)) u =
      some ({ u with v := fun w => if w ∈ vs then setLane (u.v w) 64 1 (u.gpr z) else u.v w }, [])
  | [], u => by
    simp only [List.map_nil, execBlock, List.not_mem_nil, ↓reduceIte]
  | v :: vs, u => by
    simp only [List.map_cons, execBlock, isa, reduceExec, VOp.eval, show 1 < 2 by decide, ↓reduceIte,
      Option.map_some]
    rw [inss_run z vs _]
    simp only [addrs, List.map_nil, List.nil_append, Option.map_some, State.setV, List.mem_cons,
      Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    funext w
    by_cases h : w ∈ vs
    · by_cases hw : w = v
      · subst hw; simp [h, setLane_twice]
      · simp [h, hw]
    · by_cases hw : w = v
      · subst hw; simp [h]
      · simp [h, hw]

/-- What `x1` holds after the `movz`s of `cl`: zero if `cl` clears it,
else what it held. -/
def clearedX1 (cl : Clear) (u : State) : BitVec 64 := if Reg.x1 ∈ cl.gprs then 0 else u.gpr .x1

/-- The state after `clearsOf cl` from `u`. -/
def cleared (cl : Clear) (u : State) : State :=
  { u with
    gpr := fun q => if q ∈ cl.gprs then 0 else u.gpr q
    v := fun w => if w ∈ cl.his then setLane (u.v w) 64 1 (clearedX1 cl u) else if w ∈ cl.vecs then 0 else u.v w
    nf := (clearedX1 cl u &&& clearedX1 cl u).msb
    zf := decide ((clearedX1 cl u &&& clearedX1 cl u) = 0)
    c := false
    vf := false }

/-- What a `Clear` must be: within the registers the calling convention does
not preserve, the high halves of `his` apart from `vecs`. -/
structure _root_.VG.Impl.Scrub.AArch64.Clear.WF (cl : Clear) : Prop where
  gprs : ∀ q ∈ cl.gprs, q ∈ allGprs
  vecs : ∀ w ∈ cl.vecs, w ∈ allVecs
  his : ∀ w ∈ cl.his, w ∈ hiVecs

theorem hi_not_all : ∀ w, w ∈ hiVecs → w ∉ allVecs := by decide

theorem preserved_not_all : ∀ q, q ∈ preserved → q ∉ allGprs := by decide

theorem hi_of_preservedV : ∀ w, w ∈ preservedV → w ∈ hiVecs := by decide

theorem _root_.VG.Impl.Scrub.AArch64.Clear.WF.disj {cl : Clear} (h : cl.WF) {w : VReg} (hw : w ∈ cl.his) : w ∉ cl.vecs :=
  fun hv => hi_not_all w (h.his w hw) (h.vecs w hv)

theorem clearAll_wf : Clear.all.WF := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- `c` writes none of the registers the calling convention does not
preserve but those of `cl`: they hold on return what they held on entry. -/
structure _root_.VG.Impl.Scrub.AArch64.Clear.Keeps (cl : Clear) (c : Prog isa) : Prop where
  gpr : ∀ q ∈ allGprs, q ∉ cl.gprs → ∀ {s t u}, Exec isa c s t u → u.gpr q = s.gpr q
  vec : ∀ w, (w ∈ allVecs ∧ w ∉ cl.vecs) ∨ (w ∈ hiVecs ∧ w ∉ cl.his) →
    ∀ {s t u}, Exec isa c s t u → u.v w = s.v w

theorem clearAll_keeps (c : Prog isa) : Clear.all.Keeps c :=
  ⟨fun _ h h' => absurd h h', fun _ h => by
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact absurd h h'⟩

theorem codeNoCalls_eq (c : Prog isa) : codeNoCalls c = c.noCalls := by
  induction c with
  | block is => rfl
  | seq a b iha ihb => simp only [codeNoCalls, Code.noCalls, iha, ihb]
  | ite _ t e iht ihe => simp only [codeNoCalls, Code.noCalls, iht, ihe]
  | loop b _ ih => simp only [codeNoCalls, Code.noCalls, ih]
  | call _ b ih => rfl
  | frame i b j ih => rfl
  | icall i _ b n ihb ihn => rfl

/-- `codeAny` is `any` of the code's instructions. -/
theorem codeAny_eq (p : Instr → Bool) (c : Prog isa) : codeAny p c = (instrs c).any p := by
  have h : c.all (fun i => !p i) = (instrs c).all fun i => !p i := by
    induction c with
    | block is => rfl
    | _ => simp [Code.all, instrs, List.all_append, Bool.and_assoc, *]
  rw [codeAny, Code.allOnce_eq (M := isa), h, List.not_all_eq_any_not]
  simp

theorem _root_.VG.Impl.Scrub.AArch64.Clear.of_wf (c : Prog isa) : (Clear.of c).WF :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => (List.mem_filter.mp h).1⟩

theorem _root_.VG.Impl.Scrub.AArch64.Clear.of_keeps (c : Prog isa) : (Clear.of c).Keeps c := by
  refine ⟨fun q hq hn s t u e => ?_, fun w hw s t u e => ?_⟩
  · have hf : ¬ ((instrs c).any (fun i => clobbers i q) || (!c.noCalls && linkRegs.contains q)) = true :=
      fun h => hn (List.mem_filter.mpr ⟨hq, by rw [codeAny_eq, codeNoCalls_eq]; exact h⟩)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, not_or,
      not_exists, not_and, Bool.not_eq_true, List.contains_iff_mem] at hf
    refine Exec.gpr (fun i hi => ?_) e ?_
    · exact hf.1 i hi
    · by_cases hc : c.noCalls = true
      · exact .inl hc
      · exact .inr (fun hl => hf.2 (by simpa using hc) hl)
  · refine Exec.vec (fun i hi => Bool.eq_false_iff.mpr fun he => ?_) e
    rcases hw with ⟨ha, hn⟩ | ⟨ha, hn⟩
    · exact hn (List.mem_filter.mpr ⟨ha, by rw [codeAny_eq]; exact List.any_eq_true.mpr ⟨i, hi, by simp [he]⟩⟩)
    · exact hn (List.mem_filter.mpr ⟨ha, by rw [codeAny_eq]; exact List.any_eq_true.mpr ⟨i, hi, by simp [he]⟩⟩)

/-- `x1` after the clearing agrees in two runs whose registers agree on entry. -/
theorem clearedX1_agree {cl : Clear} {c : Prog isa} (hk : cl.Keeps c) {s₁ s₂ u₁ u₂ : State}
    {t₁ t₂ : List Leak} (f₁ : Exec isa c s₁ t₁ u₁) (f₂ : Exec isa c s₂ t₂ u₂)
    (hg : s₁.gpr .x1 = s₂.gpr .x1) : clearedX1 cl u₁ = clearedX1 cl u₂ := by
  unfold clearedX1
  by_cases h1 : Reg.x1 ∈ cl.gprs
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    rw [hk.gpr .x1 (by decide) h1 f₁, hk.gpr .x1 (by decide) h1 f₂]; exact hg

theorem clears_run {cl : Clear} (hwf : cl.WF) (u : State) :
    execBlock isa (clearsOf cl) u = some (cleared cl u, []) := by
  unfold clearsOf
  rw [execBlock_append (M := isa), execBlock_append (M := isa), execBlock_append (M := isa), movzs_run,
    Option.bind_some, movis_run, Option.map_some, Option.bind_some]
  have ht : ∀ w : State, execBlock isa [.tst .x .x1 .x1] w =
      some ({ w with
        nf := (w.gpr .x1 &&& w.gpr .x1).msb
        zf := decide ((w.gpr .x1 &&& w.gpr .x1) = 0)
        c := false
        vf := false }, []) := by
    intro w
    simp [execBlock, isa, reduceExec, State.read, addrs]
  rw [ht, Option.map_some, Option.bind_some, inss_run .x1 cl.his _]
  simp only [Option.map_some, List.append_nil, cleared, clearedX1, Option.some.injEq, Prod.mk.injEq, and_true]
  congr 1
  funext w
  by_cases h : w ∈ cl.his
  · simp [h, hwf.disj h]
  · simp [h]

theorem preserved_of {q : Reg} (h0 : q ≠ .x0) (h : q ∉ allGprs) : q ∈ preserved := by
  cases q <;> simp_all [allGprs, preserved]

theorem vreg_cover (w : VReg) (h : w ∉ hiVecs) : w ∈ allVecs := by
  cases w <;> simp_all [hiVecs, allVecs]

theorem preservedV_of {w : VReg} (h : w ∈ hiVecs) : w ∈ preservedV := by
  cases w <;> simp_all [hiVecs, preservedV]

theorem setLane_hi0 {x y : BitVec 128} {z : BitVec 64} (h : x.extractLsb' 0 64 = y.extractLsb' 0 64) :
    setLane x 64 1 z = setLane y 64 1 z := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : i < 64 → x.getLsbD i = y.getLsbD i := fun h64 => by
    have := congrArg (fun z : BitVec 64 => z.getLsbD i) h
    simpa [BitVec.getLsbD_extractLsb', h64] using this
  by_cases h64 : i < 64
  · simp [setLane, BitVec.getLsbD_and, hb h64]
  · have hm : (18446744073709551615#128).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide,
        Nat.testBit_two_pow_sub_one]
      simp [h64]
    simp only [setLane]
    simp [hm]

theorem setLane_lo (x : BitVec 128) (z : BitVec 64) : (setLane x 64 1 z).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 128 := by omega
  simp [setLane, hi, hi']
  have hm : (18446744073709551615#128).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
    simp [hi, hi']
  simp [hm]

/-! ### The clears called -/

/-- The state after `clearsCall his` from `u`. -/
def clearedC (his : List VReg) (u : State) : State :=
  { u with
    gpr := fun q => if q = .x9 then u.gpr .x30 else if q ∈ allGprs then 0 else u.gpr q
    v := fun w => if w ∈ his then setLane (u.v w) 64 1 0 else if w ∈ allVecs then 0 else u.v w
    nf := false
    zf := true
    c := false
    vf := false
    unknowns := fun n => u.unknowns (n + 4) }

theorem callClear_wf : (⟨callGprs, allVecs, []⟩ : Clear).WF :=
  ⟨by decide, fun _ h => h, fun _ h => by cases h⟩

/-- The state in which `clearRegs` runs, called by `clearsCall` from `u`. -/
def callEntryC (u : State) : State :=
  { u.write .x .x9 (u.gpr .x30) with
    gpr := fun r =>
      if r = .x30 then u.unknowns 0 else if r = .x16 then u.unknowns 1
      else if r = .x17 then u.unknowns 2 else (u.write .x .x9 (u.gpr .x30)).gpr r
    c := (u.unknowns 3).getLsbD 0
    nf := (u.unknowns 3).getLsbD 1
    zf := (u.unknowns 3).getLsbD 2
    vf := (u.unknowns 3).getLsbD 3
    unknowns := fun n => u.unknowns (n + 4) }

/-- The high halves cleared: `v31`, whose low half they get, is zero. -/
theorem hisClear_run : ∀ (his : List VReg) (u : State), .v31 ∉ his → u.v .v31 = 0 →
    execBlock isa (clearHis his) u =
      some ({ u with v := fun w => if w ∈ his then setLane (u.v w) 64 1 0 else u.v w }, [])
  | [], u, _, _ => by simp only [clearHis, List.map_nil, execBlock, List.not_mem_nil, ↓reduceIte]
  | v :: his, u, hn, h0 => by
    have hv : VReg.v31 ≠ v := fun h => hn (h ▸ List.mem_cons_self ..)
    have hn' : VReg.v31 ∉ his := fun h => hn (List.mem_cons_of_mem _ h)
    have hz : (u.v .v31).extractLsb' (64 * 0) 64 = (0 : BitVec 64) := by rw [h0]; rfl
    simp only [clearHis, List.map_cons, execBlock, isa, reduceExec, VOp.eval, VArr.esize, show 1 < 128 / 64 by decide,
      show 0 < 128 / 64 by decide, and_self, ↓reduceIte, Option.map_some, hz]
    rw [show (List.map (fun v => Instr.vop (.insE .d2 v 1 .v31 0)) his) = clearHis his from rfl,
      hisClear_run his _ hn' (by simp [State.setV, hv, h0])]
    simp only [addrs, List.map_nil, List.nil_append, Option.map_some, State.setV, List.mem_cons,
      Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    funext w
    by_cases h : w ∈ his
    · by_cases hw : w = v
      · subst hw; simp [h, setLane_twice]
      · simp [h, hw]
    · by_cases hw : w = v
      · subst hw; simp [h]
      · simp [h, hw]

theorem hiVecs_v31 : VReg.v31 ∉ hiVecs := by decide

theorem callHis_sub {his : List VReg} (hh : ∀ w ∈ his, w ∈ hiVecs) : ∀ w ∈ callHis his, w ∈ hiVecs := by
  unfold callHis; split
  · exact fun _ h => h
  · exact hh

theorem mem_callHis {his : List VReg} (hh : ∀ w ∈ his, w ∈ hiVecs) {w : VReg} (h : w ∈ his) : w ∈ callHis his := by
  unfold callHis; split
  · exact hh w h
  · exact h

theorem clearsCall_run (his : List VReg) (hh : ∀ w ∈ his, w ∈ hiVecs) (u : State) :
    Exec isa (clearsCall his) u [] (clearedC (callHis his) u) := by
  have hsave : execBlock isa [.addImm .x .x9 .x30 0] u = some (u.write .x .x9 (u.gpr .x30), []) := by
    simp [execBlock, isa, reduceExec, addrs, State.read]
  have hcall : isa.call (u.write .x .x9 (u.gpr .x30)) = some (callEntryC u) := rfl
  have hret : ∀ s : State, s.gpr .x30 = (callEntryC u).gpr .x30 → isa.ret (callEntryC u) s = some s := fun s h => by
    simp only [isa, ret, h, ↓reduceIte]
  have hx : ∀ s : State, s.gpr .x9 = u.gpr .x30 →
      execBlock isa [.addImm .x .x30 .x9 0] s = some (s.write .x .x30 (u.gpr .x30), []) := fun s h => by
    simp [execBlock, isa, reduceExec, addrs, State.read, h]
  -- The state after `clearRegs`, and it with the high halves `l` cleared, then the return address restored.
  have hfin : ∀ l : List VReg, (∀ w ∈ l, w ∈ hiVecs) →
      ({ cleared ⟨callGprs, allVecs, []⟩ (callEntryC u) with
          v := fun w => if w ∈ l then setLane ((cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).v w) 64 1 0
            else (cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).v w } : State).write .x .x30 (u.gpr .x30) =
        clearedC l u := by
    intro l hl
    have hm : ∀ q, q ∈ allGprs → q ≠ .x9 → q ∈ callGprs := by decide
    have hm' : ∀ q, q ∈ callGprs → q ∈ allGprs ∧ q ≠ .x9 ∧ q ≠ .x30 := by decide
    simp only [cleared, clearedC, State.write, callEntryC, clearedX1, show Reg.x1 ∈ callGprs by decide, ↓reduceIte]
    congr 1
    · funext q
      by_cases hc : q ∈ callGprs
      · obtain ⟨ha, h9, h30⟩ := hm' q hc
        simp only [hc, ha, h9, h30, ↓reduceIte]
      · by_cases h9 : q = .x9
        · simp [h9, show Reg.x9 ∉ callGprs by decide]
        · have ha : q ∉ allGprs := fun h => hc (hm q h h9)
          by_cases h30 : q = .x30
          · simp [h30, show Reg.x30 ∉ allGprs by decide]
          · have h16 : q ≠ .x16 := by rintro rfl; exact ha (by decide)
            have h17 : q ≠ .x17 := by rintro rfl; exact ha (by decide)
            simp only [hc, ha, h9, h30, h16, h17, ↓reduceIte]
    · funext w
      by_cases h : w ∈ l
      · simp only [h, hi_not_all w (hl w h), ↓reduceIte, List.not_mem_nil]
      · simp only [h, ↓reduceIte, List.not_mem_nil]
  have hC31 : ∀ s : State, (cleared ⟨callGprs, allVecs, []⟩ s).v .v31 = 0 := fun s => by
    simp [cleared, show VReg.v31 ∈ allVecs by decide]
  have hC9 : (cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).gpr .x9 = u.gpr .x30 := by
    simp [cleared, callEntryC, callGprs, State.write]
  unfold clearsCall callHis
  refine Exec.seq (t₁ := []) (t₂ := []) (Exec.block hsave) ?_
  split
  · have hbody : execBlock isa (clearsOf ⟨callGprs, allVecs, []⟩ ++ clearHis hiVecs) (callEntryC u) =
        some ({ cleared ⟨callGprs, allVecs, []⟩ (callEntryC u) with
          v := fun w => if w ∈ hiVecs then
              setLane ((cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).v w) 64 1 0
            else (cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).v w }, []) := by
      rw [execBlock_append (M := isa), clears_run callClear_wf, Option.bind_some,
        hisClear_run hiVecs _ hiVecs_v31 (hC31 (callEntryC u))]
      rfl
    refine Exec.seq (t₁ := []) (t₂ := []) (Exec.call (t := []) hcall (Exec.block hbody) (hret _ rfl)) ?_
    rw [← hfin hiVecs (fun _ h => h)]
    exact Exec.block (hx _ hC9)
  · refine Exec.seq (t₁ := []) (t₂ := [])
      (Exec.call (t := []) hcall (Exec.block (clears_run callClear_wf _)) (hret _ rfl)) ?_
    rw [← hfin his hh]
    refine Exec.block ?_
    rw [show (.addImm .x .x30 .x9 0 :: clearHis his) = ([.addImm .x .x30 .x9 0] : List Instr) ++ clearHis his from rfl,
      execBlock_append (M := isa), hx _ hC9, Option.bind_some]
    dsimp only
    rw [hisClear_run his _ (fun h => hiVecs_v31 (hh _ h)) (show ((cleared ⟨callGprs, allVecs, []⟩ (callEntryC u)).write .x
        .x30 (u.gpr .x30)).v .v31 = 0 from hC31 (callEntryC u))]
    rfl

/-- The state after `clearCode b cl` from `u`. -/
def clearedOf (b : Bool) (cl : Clear) (u : State) : State :=
  if b then clearedC (callHis cl.his) u else cleared cl u

theorem clearCode_run {b : Bool} {cl : Clear} (hwf : cl.WF) (u : State) : Exec isa (clearCode b cl) u [] (clearedOf b cl u) := by
  unfold clearCode clearedOf
  split
  · exact clearsCall_run cl.his hwf.his u
  · exact Exec.block (clears_run hwf u)

theorem clearedOf_frame (b : Bool) (cl : Clear) (u : State) : (clearedOf b cl u).rd = u.rd ∧ (clearedOf b cl u).wr = u.wr ∧
    (clearedOf b cl u).sp = u.sp ∧ (clearedOf b cl u).mem = u.mem ∧ (clearedOf b cl u).dit = u.dit := by
  unfold clearedOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem clearedOf_gpr {b : Bool} {cl : Clear} (hwf : cl.WF) (u : State) {q : Reg} (hq : q ∉ allGprs) :
    (clearedOf b cl u).gpr q = u.gpr q := by
  unfold clearedOf
  split
  · have h9 : q ≠ .x9 := by rintro rfl; exact hq (by decide)
    simp only [clearedC, h9, hq, ↓reduceIte]
  · have h : q ∉ cl.gprs := fun h => hq (hwf.gprs q h)
    simp only [cleared, h, ↓reduceIte]

theorem clearedOf_lo {b : Bool} {cl : Clear} (hwf : cl.WF) (u : State) {w : VReg} (hw : w ∈ hiVecs) :
    ((clearedOf b cl u).v w).extractLsb' 0 64 = (u.v w).extractLsb' 0 64 := by
  have hna := hi_not_all w hw
  unfold clearedOf
  split
  · simp only [clearedC]
    by_cases h : w ∈ callHis cl.his
    · simp only [h, ↓reduceIte, setLane_lo]
    · simp only [h, hna, ↓reduceIte]
  · simp only [cleared]
    by_cases h : w ∈ cl.his
    · simp only [h, ↓reduceIte, setLane_lo]
    · have hv : w ∉ cl.vecs := fun hv => hna (hwf.vecs w hv)
      simp only [h, hv, ↓reduceIte]

theorem clearedOf_unknowns (b : Bool) (cl : Clear) {u₁ u₂ : State} (h : u₁.unknowns = u₂.unknowns) :
    (clearedOf b cl u₁).unknowns = (clearedOf b cl u₂).unknowns := by
  unfold clearedOf
  split
  · simp only [clearedC, h]
  · exact h

/-- After the clears, two runs of `c` from states that agree outside the buffers agree on
every register but `x0`, and the flags. -/
theorem clearedOf_agree {b : Bool} {cl : Clear} {c : Prog isa} (hwf : cl.WF) (hkp : cl.Keeps c) {s₁ s₂ u₁ u₂ : State}
    {t₁ t₂ : List Leak} (f₁ : Exec isa c s₁ t₁ u₁) (f₂ : Exec isa c s₂ t₂ u₂)
    (ha₁ : abiPreserved s₁ u₁) (ha₂ : abiPreserved s₂ u₂) (hg : ∀ q, q ≠ .x0 → s₁.gpr q = s₂.gpr q)
    (hvv : s₁.v = s₂.v) :
    (∀ q, q ≠ .x0 → (clearedOf b cl u₁).gpr q = (clearedOf b cl u₂).gpr q) ∧
      (clearedOf b cl u₁).v = (clearedOf b cl u₂).v ∧
      (clearedOf b cl u₁).c = (clearedOf b cl u₂).c ∧ (clearedOf b cl u₁).nf = (clearedOf b cl u₂).nf ∧
      (clearedOf b cl u₁).zf = (clearedOf b cl u₂).zf ∧ (clearedOf b cl u₁).vf = (clearedOf b cl u₂).vf := by
  have hpres : ∀ q, q ≠ .x0 → q ∉ allGprs → u₁.gpr q = u₂.gpr q := fun q h0 hq => by
    have := preserved_of h0 hq
    rw [ha₁.1 q this, ha₂.1 q this]; exact hg q h0
  have hlo : ∀ w ∈ hiVecs, (u₁.v w).extractLsb' 0 64 = (u₂.v w).extractLsb' 0 64 := fun w hw => by
    have := preservedV_of hw
    rw [ha₁.2.2 w this, ha₂.2.2 w this, hvv]
  have hX := clearedX1_agree hkp f₁ f₂ (hg .x1 (by decide))
  have hvec : ∀ w, w ∉ cl.his → (w ∈ hiVecs ∨ w ∉ cl.vecs) → u₁.v w = u₂.v w := fun w hh hv => by
    have hk : (w ∈ allVecs ∧ w ∉ cl.vecs) ∨ (w ∈ hiVecs ∧ w ∉ cl.his) := by
      by_cases hi : w ∈ hiVecs
      · exact .inr ⟨hi, hh⟩
      · exact .inl ⟨vreg_cover w hi, hv.resolve_left hi⟩
    rw [hkp.vec w hk f₁, hkp.vec w hk f₂, hvv]
  unfold clearedOf
  split
  · refine ⟨fun q h0 => ?_, ?_, rfl, rfl, rfl, rfl⟩
    · simp only [clearedC]
      by_cases h9 : q = .x9
      · simp only [h9, ↓reduceIte]; exact hpres .x30 (by decide) (by decide)
      · by_cases hq : q ∈ allGprs
        · simp only [h9, hq, ↓reduceIte]
        · simp only [h9, hq, ↓reduceIte]; exact hpres q h0 hq
    · funext w
      simp only [clearedC]
      by_cases hc : w ∈ callHis cl.his
      · simp only [hc, ↓reduceIte]; exact setLane_hi0 (hlo w (callHis_sub hwf.his w hc))
      · have hh : w ∉ cl.his := fun h => hc (mem_callHis hwf.his h)
        by_cases ha : w ∈ allVecs
        · simp only [hc, ha, ↓reduceIte]
        · simp only [hc, ha, ↓reduceIte]
          refine hvec w hh (.inl ?_)
          by_contra hn
          exact ha (vreg_cover w hn)
  · refine ⟨fun q h0 => ?_, ?_, rfl, ?_, ?_, rfl⟩
    · simp only [cleared]
      by_cases hq : q ∈ cl.gprs
      · simp only [hq, ↓reduceIte]
      · simp only [hq, ↓reduceIte]
        by_cases hga : q ∈ allGprs
        · rw [hkp.gpr q hga hq f₁, hkp.gpr q hga hq f₂]; exact hg q h0
        · exact hpres q h0 hga
    · funext w
      simp only [cleared, hX]
      by_cases hh : w ∈ cl.his
      · simp only [hh, ↓reduceIte]; exact setLane_hi0 (hlo w (hwf.his w hh))
      · by_cases hv : w ∈ cl.vecs
        · simp only [hh, hv, ↓reduceIte]
        · simp only [hh, hv, ↓reduceIte]; exact hvec w hh (.inr hv)
    · simp only [cleared, hX]
    · simp only [cleared, hX]

/-- The bits of `x0` above an `rb`-bit result are zero after `retFix rb`, and
its low `rb` bits are what they were. -/
theorem retFix_hi {rb : Nat} (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (s : State) :
    ∃ g, execBlock isa (retFix rb) s = some ({ s with gpr := g }, []) ∧ (∀ q, q ≠ .x0 → g q = s.gpr q) ∧
      g .x0 >>> rb = (0 : BitVec 64) ∧ (g .x0).setWidth rb = (s.gpr .x0).setWidth rb := by
  rcases hrb with rfl | rfl | rfl
  · refine ⟨fun q => if q = .x0 then 0 else s.gpr q, ?_, fun q hq => by simp [hq], by simp, ?_⟩
    · simp [retFix, execBlock, isa, reduceExec, addrs, State.write]
    · apply BitVec.eq_of_toNat_eq
      have h1 := ((0 : BitVec 64).setWidth 0).isLt
      have h2 := ((s.gpr .x0).setWidth 0).isLt
      simp only [Nat.pow_zero] at h1 h2
      simp only [↓reduceIte]
      omega
  · refine ⟨fun q => if q = .x0 then ((s.gpr .x0).setWidth 32 + 0).setWidth 64 else s.gpr q, ?_,
      fun q hq => by simp [hq], ?_, by simp⟩
    · simp [retFix, execBlock, isa, reduceExec, addrs, State.write, State.read]
    · apply BitVec.eq_of_toNat_eq
      have := ((s.gpr .x0).setWidth 32).isLt
      simp only [↓reduceIte, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow]
      simp only [BitVec.toNat_setWidth] at this
      apply Nat.div_eq_of_lt
      omega
  · refine ⟨s.gpr, by simp [retFix, execBlock], fun _ _ => rfl, ?_, rfl⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (s.gpr .x0).isLt
    exact Nat.div_eq_of_lt this

/-! ## The theorem -/

open VG.AArch64.Scrub VG.AArch64.RTaintG in
theorem scrubSel_range {W : Nat} (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (c : Prog isa) :
    scrubSel W (List.range (W / 16)) c = .seq c (scrubTailG W (List.range (W / 16))) := by
  have : List.range (W / 16) ≠ [] := by simp; omega
  cases h : List.range (W / 16) with
  | nil => exact absurd h this
  | cons a l => rfl

/-- `scrubAll W` of a nonempty frame: the code, the clears, then the tail. -/
theorem scrubAll_eq {W rb : Nat} {cl : Clear} (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (c : Prog isa) :
    scrubAll W rb cl c = .seq (withRet rb (.seq c (clearCode false cl))) (scrubTail W) := by
  unfold scrubAll
  simp only [show ¬ W < 16 by omega, ↓reduceIte]
  rfl

/-- `scrubAllC W` of a nonempty frame. -/
theorem scrubAllC_eq {W rb : Nat} {cl : Clear} (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (c : Prog isa) :
    scrubAllC W rb cl c = .seq (withRet rb (.seq c (clearCode true cl))) (scrubTail W) := by
  unfold scrubAllC
  simp only [show ¬ W < 16 by omega, ↓reduceIte]

theorem range_ok {W : Nat} : ∀ k ∈ List.range (W / 16), 16 * k + 16 ≤ W := by
  intro k hk; have := List.mem_range.mp hk; omega

open VG.AArch64.Scrub in
theorem zeroG_all {W : Nat} (hW : W % 16 = 0) {b x : Addr} (m : Mem) (h : (x - b).toNat < W) :
    zeroG b (List.range (W / 16)) m x = 0 := by
  have hin : inG b (List.range (W / 16)) x = true := by
    simp only [inG, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨(x - b).toNat / 16, by omega, by omega, by omega⟩
  simp [zeroG, hin]

/-- The bytes outside the `W` bytes below `sp` are outside the `n ≤ W` bytes below it. -/
theorem not_below {sp x : Addr} {n W : Nat} (hn : n ≤ W) (hW : W ≤ sp.toNat)
    (h : ¬ (x - (sp - BitVec.ofNat 64 W)).toNat < W) : ¬ (below sp n).Contains x 1 := by
  intro hc
  have hs := below_sub (sp := sp) hn (by have := sp.isLt; omega) x hc
  simp only [Region.Contains] at hs
  omega

open VG.AArch64.Scrub in
/-- `T` zeroes the `W` bytes below the stack pointer and releases them, as
`scrubTailG W` does but for `x9` and `x10`, which it leaves functions of the
stack pointer and of `x10` (`TailRunF`), from any state that has them, with a
trace of the stack pointer alone. -/
def TailOk (W : Nat) (T : Prog isa) : Prop :=
  ∃ (g9 : Addr → BitVec 64) (f10 : BitVec 64 → BitVec 64) (tr : Addr → List Leak),
    ∀ u : State, W ≤ u.sp.toNat → ∃ u', Exec isa T u (tr u.sp) u' ∧ TailRunF g9 f10 W u u'

open VG.AArch64.Scrub VG.AArch64.RTaintG VG.AArch64.RTaintF in
/-- Code verified against its contract, whose frames stay within the `W`
bytes below the stack pointer (which the contract leaves it), that writes no
PSTATE.DIT and calls indirectly only functions whose addresses two runs
that agree on what is public agree on, followed by the clearing of the
registers it may write, the result's fix and a tail that zeroes those `W`
bytes (`TailOk`), returns without secret residue with an `rb`-bit result. -/
theorem noResidue_scrubAllT {b : Bool} {c T : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : Verified target c k) (hW : W % 16 = 0) (hT : TailOk W T)
    (hsp : ∀ s, k.pre s → W ≤ s.sp.toNat) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : c.all (fun i => !i.writesDit) = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (.seq (withRet rb (.seq c (clearCode b cl))) T) k rb := by
  obtain ⟨g9, f10, trf, hT⟩ := hT
  intro s₁ s₂ t₁ t₂ s₁'' s₂'' h₁ h₂ hp ho hu e₁ e₂
  -- One run: the code, the clearing, the result's fix and the tail.
  have run : ∀ s t s'', k.pre s → Exec isa (.seq (withRet rb (.seq c (clearCode b cl)))
      T) s t s'' →
      ∃ (t' : List Leak) (u : State) (g : Reg → BitVec 64), Exec isa c s t' u ∧ abiPreserved s u ∧
        (∀ q, q ≠ .x0 → g q = (clearedOf b cl u).gpr q) ∧ g .x0 >>> rb = (0 : BitVec 64) ∧ TailRunF g9 f10 W { clearedOf b cl u with gpr := g } s'' := by
    intro s t s'' hs e
    obtain ⟨t', u, f, ha, -⟩ := hv.1 s hs
    cases e with
    | seq ea eb =>
    cases ea with
    | seq ea eb' =>
    cases ea with
    | seq ec ecl =>
    obtain ⟨-, rfl⟩ := Exec.det f ec
    obtain ⟨-, rfl⟩ := Exec.det (clearCode_run hwf u) ecl
    cases eb' with
    | block hb' =>
    obtain ⟨g, hg, hgq, hg0, -⟩ := retFix_hi hrb (clearedOf b cl u)
    rw [hg] at hb'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
    obtain ⟨u', x, tr⟩ := hT { clearedOf b cl u with gpr := g }
      (by show W ≤ (clearedOf b cl u).sp.toNat; rw [(clearedOf_frame b cl u).2.2.1, ha.2.1]; exact hsp s hs)
    obtain ⟨-, rfl⟩ := Exec.det eb x
    exact ⟨t', u, g, f, ha, hgq, hg0, tr⟩
  obtain ⟨t₁', u₁, g₁, f₁, ha₁, hgq₁, hg0₁, tr₁⟩ := run s₁ t₁ s₁'' h₁ e₁
  obtain ⟨t₂', u₂, g₂, f₂, ha₂, hgq₂, hg0₂, tr₂⟩ := run s₂ t₂ s₂'' h₂ e₂
  obtain ⟨hrd, hwr, hg, -, hsp0, hc, hn, hz, hvf, hdi, hvv, hm⟩ := ho
  obtain ⟨hrd₁, hwr₁, hsp₁⟩ := Exec.rdwr f₁
  obtain ⟨hrd₂, hwr₂, hsp₂⟩ := Exec.rdwr f₂
  have hU : u₁.unknowns = u₂.unknowns :=
    (Exec.unknowns_agreeS f₁ [] [] f₂ (hsy s₁ s₂ hp) hu
      (by rw [List.append_nil, List.append_nil]; exact hv.2.1 _ _ _ _ _ _ h₁ h₂ hp f₁ f₂)).2
  have hspu : u₁.sp = u₂.sp := by rw [hsp₁, hsp₂, hsp0]
  obtain ⟨fr₁, fw₁, fs₁, fm₁, fd₁⟩ := clearedOf_frame b cl u₁
  obtain ⟨fr₂, fw₂, fs₂, fm₂, fd₂⟩ := clearedOf_frame b cl u₂
  obtain ⟨Ag, Av, Ac, An, Az, Af⟩ := clearedOf_agree hwf hkp f₁ f₂ ha₁ ha₂ hg hvv
  have Au := clearedOf_unknowns b cl hU
  refine ⟨by rw [tr₁.rd, tr₂.rd]; exact fr₁.trans (hrd₁.trans (hrd.trans (hrd₂.symm.trans fr₂.symm))),
    by rw [tr₁.wr, tr₂.wr]; exact fw₁.trans (hwr₁.trans (hwr.trans (hwr₂.symm.trans fw₂.symm))), fun q hq0 => ?_, ?_,
    by rw [tr₁.sp, tr₂.sp]; exact fs₁.trans (hspu.trans fs₂.symm), by rw [tr₁.c, tr₂.c]; exact Ac,
    by rw [tr₁.nf, tr₂.nf]; exact An, by rw [tr₁.zf, tr₂.zf]; exact Az, by rw [tr₁.vf, tr₂.vf]; exact Af,
    by
      rw [tr₁.dit, tr₂.dit]
      exact fd₁.trans ((Exec.dit hdit f₁).trans (hdi.trans ((Exec.dit hdit f₂).symm.trans fd₂.symm))), ?_, ?_⟩
  · have hreg : ∀ q, q ≠ .x0 → g₁ q = g₂ q := by
      intro q hq0
      rw [hgq₁ q hq0, hgq₂ q hq0]; exact Ag q hq0
    rw [tr₁.gpr, tr₂.gpr]
    by_cases h9 : q = .x9
    · simp only [h9, ↓reduceIte]; show g9 (clearedOf b cl u₁).sp = g9 (clearedOf b cl u₂).sp; rw [fs₁, fs₂, hspu]
    · by_cases h10 : q = .x10
      · simp only [h10, reduceCtorEq, ↓reduceIte]
        exact congrArg f10 (hreg .x10 (by decide))
      · simp only [h9, h10, ↓reduceIte]
        exact hreg q hq0
  · rw [tr₁.gpr, tr₂.gpr]
    simp only [reduceCtorEq, ↓reduceIte, hg0₁, hg0₂]
  · rw [tr₁.v, tr₂.v]
    funext w
    by_cases h31 : w = .v31
    · simp [h31]
    · simp only [h31, ↓reduceIte]
      exact congrFun Av w
  · intro x hx
    rw [tr₁.rd, tr₁.wr] at hx
    change ∀ r ∈ (clearedOf b cl u₁).rd ++ (clearedOf b cl u₁).wr, ¬ r.Contains x 1 at hx
    rw [fr₁, fw₁] at hx
    rw [tr₁.mem, tr₂.mem]
    show lose (zeroG ((clearedOf b cl u₁).sp - _) _ (clearedOf b cl u₁).mem) ((clearedOf b cl u₁).sp - _) W
        (clearedOf b cl u₁).unknowns x =
      lose (zeroG ((clearedOf b cl u₂).sp - _) _ (clearedOf b cl u₂).mem) ((clearedOf b cl u₂).sp - _) W
        (clearedOf b cl u₂).unknowns x
    rw [fs₁, fs₂, fm₁, fm₂, ← hspu, ← Au]
    by_cases hin : (x - (u₁.sp - BitVec.ofNat 64 W)).toNat < W
    · exact lose_agree (by rw [zeroG_all hW _ hin, zeroG_all hW _ hin])
    · rw [lose_out hin, lose_out hin, zeroG_out range_ok _ hin, zeroG_out range_ok _ hin]
      have hd64 : 16 * c.aarch64Depth < 2 ^ 64 := by
        have := hsp s₁ h₁; have := s₁.sp.isLt; omega
      have hout : ∀ (s u : State), u.sp = s.sp → u.wr = s.wr → W ≤ s.sp.toNat →
          Frame (s.wr ++ [below s.sp (16 * c.aarch64Depth)]) s.mem u.mem →
          (∀ r ∈ s.wr, ¬ r.Contains x 1) → ¬ (x - (u.sp - BitVec.ofNat 64 W)).toNat < W → u.mem x = s.mem x := by
        intro s u hsp' _ hWs hf hw hn
        refine hf x fun r hr => ?_
        rcases List.mem_append.mp hr with hr | hr
        · exact hw r hr
        · simp only [List.mem_singleton] at hr; subst hr
          rw [hsp'] at hn
          exact not_below hd hWs hn
      rw [hrd₁, hwr₁] at hx
      have hx₂ : ∀ r ∈ s₂.wr, ¬ r.Contains x 1 := fun r hr => hx r (List.mem_append_right _ (hwr ▸ hr))
      rw [hout s₁ u₁ hsp₁ hwr₁ (hsp s₁ h₁) (Exec.frameSp f₁ hd64)
          (fun r hr => hx r (List.mem_append_right _ hr)) hin,
        hout s₂ u₂ hsp₂ hwr₂ (hsp s₂ h₂) (Exec.frameSp f₂ hd64) hx₂ (by rw [← hspu]; exact hin)]
      exact hm x hx

open VG.AArch64.Scrub in
/-- `scrubTailG W` zeroes the `W` bytes below the stack pointer. -/
theorem tailOk_g {W : Nat} (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) :
    TailOk W (scrubTailG W (List.range (W / 16))) :=
  ⟨fun sp => sp - BitVec.ofNat 64 W, id, fun sp => tailTraceG sp W (List.range (W / 16)),
    fun u h => let ⟨u', e, r⟩ := tailG_run hW range_ok u h; ⟨u', e, r.toF⟩⟩

open VG.AArch64.Scrub in
/-- `scrubTailL W` zeroes the `W` bytes below the stack pointer. -/
theorem tailOk_l {W : Nat} (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) : TailOk W (scrubTailL W) :=
  ⟨fun sp => sp - BitVec.ofNat 64 W + BitVec.ofNat 64 (16 * (4 * (W / 64))), fun _ => 0, fun sp => tailLoopTr sp W,
    fun u h => tailL_run hW u h⟩

open VG.AArch64.Scrub in
/-- `scrubTailLoop W` zeroes the `W` bytes below the stack pointer. -/
theorem tailOk_loop {W : Nat} (hW : 64 ≤ W ∧ W < 4096 ∧ W % 16 = 0) : TailOk W (scrubTailLoop W) :=
  ⟨fun sp => sp - BitVec.ofNat 64 W + BitVec.ofNat 64 (16 * (4 * (W / 64))), fun _ => 0, fun sp => tailLoopTr sp W,
    fun u h => tailLoop_run hW u h⟩

open VG.AArch64.Scrub in
/-- `scrubTail W` zeroes the `W` bytes below the stack pointer. -/
theorem tailOk_tail {W : Nat} (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) : TailOk W (scrubTail W) := by
  unfold scrubTail
  split
  · exact tailOk_loop ⟨by omega, hW.2⟩
  · exact tailOk_g hW

/-- Code verified against its contract, whose frames stay within the `W`
bytes below the stack pointer (which the contract leaves it), that writes no
PSTATE.DIT and calls indirectly only functions whose addresses two runs
that agree on what is public agree on, run by `scrubAll W rb`, returns
without secret residue with an `rb`-bit result. -/
theorem noResidue_scrubAll {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : Verified target c k) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hsp : ∀ s, k.pre s → W ≤ s.sp.toNat) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : c.all (fun i => !i.writesDit) = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (scrubAll W rb cl c) k rb := by
  rw [scrubAll_eq hW]
  exact noResidue_scrubAllT hwf hkp hv hW.2.2 (tailOk_tail hW) hsp hd hdit hsy hrb

/-- `noResidue_scrubAll` for `4080 < W < 8176` bytes, zeroed by `scrubAllL`. -/
theorem noResidue_scrubAllL {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : Verified target c k) (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0)
    (hsp : ∀ s, k.pre s → W ≤ s.sp.toNat) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : c.all (fun i => !i.writesDit) = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (scrubAllL W rb cl c) k rb :=
  noResidue_scrubAllT (b := false) hwf hkp hv hW.2.2 (tailOk_l hW) hsp hd hdit hsy hrb

/-! ## Code without frames -/

open VG.AArch64.Scrub VG.AArch64.RTaintG VG.AArch64.RTaintF in
/-- `noResidue_scrubAllT` for code without frames, which needs no stack zeroed. -/
theorem noResidue_scrubAllG0 {b : Bool} {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c) (hv : Verified target c k) (hd : c.aarch64Depth = 0)
    (hdit : c.all (fun i => !i.writesDit) = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (withRet rb (.seq c (clearCode b cl))) k rb := by
  intro s₁ s₂ t₁ t₂ s₁'' s₂'' h₁ h₂ hp ho hu e₁ e₂
  have run : ∀ s t s'', k.pre s → Exec isa (withRet rb (.seq c (clearCode b cl))) s t s'' →
      ∃ (t' : List Leak) (u : State) (g : Reg → BitVec 64), Exec isa c s t' u ∧ abiPreserved s u ∧
        (∀ q, q ≠ .x0 → g q = (clearedOf b cl u).gpr q) ∧ g .x0 >>> rb = (0 : BitVec 64) ∧
        s'' = { clearedOf b cl u with gpr := g } := by
    intro s t s'' hs e
    obtain ⟨t', u, f, ha, -⟩ := hv.1 s hs
    cases e with
    | seq ea eb' =>
    cases ea with
    | seq ec ecl =>
    obtain ⟨-, rfl⟩ := Exec.det f ec
    obtain ⟨-, rfl⟩ := Exec.det (clearCode_run hwf u) ecl
    cases eb' with
    | block hb' =>
    obtain ⟨g, hg, hgq, hg0, -⟩ := retFix_hi hrb (clearedOf b cl u)
    rw [hg] at hb'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb')
    exact ⟨t', u, g, f, ha, hgq, hg0, rfl⟩
  obtain ⟨t₁', u₁, g₁, f₁, ha₁, hgq₁, hg0₁, rfl⟩ := run s₁ t₁ s₁'' h₁ e₁
  obtain ⟨t₂', u₂, g₂, f₂, ha₂, hgq₂, hg0₂, rfl⟩ := run s₂ t₂ s₂'' h₂ e₂
  obtain ⟨hrd, hwr, hg, -, hsp0, hc, hn, hz, hvf, hdi, hvv, hm⟩ := ho
  obtain ⟨hrd₁, hwr₁, hsp₁⟩ := Exec.rdwr f₁
  obtain ⟨hrd₂, hwr₂, hsp₂⟩ := Exec.rdwr f₂
  have hspu : u₁.sp = u₂.sp := by rw [hsp₁, hsp₂, hsp0]
  obtain ⟨fr₁, fw₁, fs₁, fm₁, fd₁⟩ := clearedOf_frame b cl u₁
  obtain ⟨fr₂, fw₂, fs₂, fm₂, fd₂⟩ := clearedOf_frame b cl u₂
  obtain ⟨Ag, Av, Ac, An, Az, Af⟩ := clearedOf_agree hwf hkp f₁ f₂ ha₁ ha₂ hg hvv
  refine ⟨fr₁.trans (hrd₁.trans (hrd.trans (hrd₂.symm.trans fr₂.symm))),
    fw₁.trans (hwr₁.trans (hwr.trans (hwr₂.symm.trans fw₂.symm))), fun q hq0 => ?_,
    by simp only [hg0₁, hg0₂], fs₁.trans (hspu.trans fs₂.symm), Ac, An, Az, Af,
    fd₁.trans ((Exec.dit hdit f₁).trans (hdi.trans ((Exec.dit hdit f₂).symm.trans fd₂.symm))), Av, ?_⟩
  · show g₁ q = g₂ q
    rw [hgq₁ q hq0, hgq₂ q hq0]; exact Ag q hq0
  · intro x hx
    change ∀ r ∈ (clearedOf b cl u₁).rd ++ (clearedOf b cl u₁).wr, ¬ r.Contains x 1 at hx
    rw [fr₁, fw₁] at hx
    show (clearedOf b cl u₁).mem x = (clearedOf b cl u₂).mem x
    rw [fm₁, fm₂]
    have hd64 : 16 * c.aarch64Depth < 2 ^ 64 := by omega
    have hout : ∀ (s u : State), Frame (s.wr ++ [below s.sp (16 * c.aarch64Depth)]) s.mem u.mem →
        (∀ r ∈ s.wr, ¬ r.Contains x 1) → u.mem x = s.mem x := by
      intro s u hf hw
      refine hf x fun r hr => ?_
      rcases List.mem_append.mp hr with hr | hr
      · exact hw r hr
      · simp only [List.mem_singleton] at hr; subst hr
        rw [hd]
        exact not_below (W := 0) (Nat.le_refl _) (Nat.zero_le _) (by omega)
    rw [hrd₁, hwr₁] at hx
    have hx₂ : ∀ r ∈ s₂.wr, ¬ r.Contains x 1 := fun r hr => hx r (List.mem_append_right _ (hwr ▸ hr))
    rw [hout s₁ u₁ (Exec.frameSp f₁ hd64) (fun r hr => hx r (List.mem_append_right _ hr)),
      hout s₂ u₂ (Exec.frameSp f₂ hd64) hx₂]
    exact hm x hx

/-! ## Keeping the code verified -/

/-- What `Verified.scrubAll` needs of a contract: room for the `W` bytes below
the stack pointer, a postcondition that reads neither them, nor any register
but the low `rb` bits of `x0`, and a public stack pointer. -/
structure ScrubAllOk (k : Contract isa) (W rb : Nat) : Prop where
  sp : ∀ s, k.pre s → W ≤ s.sp.toNat
  post : ∀ s u u', k.pre s → k.post s u →
    (∀ a, ¬ (a - (s.sp - BitVec.ofNat 64 W)).toNat < W → u'.mem a = u.mem a) →
    (u'.gpr .x0).setWidth rb = (u.gpr .x0).setWidth rb → k.post s u'
  pub : ∀ s₁ s₂, k.pub s₁ s₂ → s₁.sp = s₂.sp

open VG.AArch64.Scrub VG.AArch64.RTaintG VG.AArch64.RTaintF in
/-- Code verified against its contract, followed by the clearing of the
registers, the result's fix and a tail that zeroes the `W` bytes below the
stack pointer (`TailOk`), is verified against it, if the contract has room
for them and its postcondition reads neither them nor the registers
(`ScrubAllOk`). -/
theorem Verified.scrubAllT {b : Bool} {c T : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hT : TailOk W T) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k W rb) :
    Verified target (.seq (withRet rb (.seq c (clearCode b cl))) T) k := by
  obtain ⟨hcor, hct, hsat⟩ := h
  obtain ⟨g9, f10, trf, hT⟩ := hT
  have hrun : ∀ s, k.pre s → ∃ t u g u'',
      Exec isa c s t u ∧ abiPreserved s u ∧ k.post s u ∧
      execBlock isa (retFix rb) (clearedOf b cl u) = some ({ clearedOf b cl u with gpr := g }, []) ∧
      (∀ q, q ≠ .x0 → g q = (clearedOf b cl u).gpr q) ∧ (g .x0).setWidth rb = ((clearedOf b cl u).gpr .x0).setWidth rb ∧
      Exec isa T { clearedOf b cl u with gpr := g } (trf (clearedOf b cl u).sp) u'' ∧
      TailRunF g9 f10 W { clearedOf b cl u with gpr := g } u'' := by
    intro s hs
    obtain ⟨t, u, he, ha, hq⟩ := hcor s hs
    obtain ⟨g, hg, hgq, -, hgx⟩ := retFix_hi hrb (clearedOf b cl u)
    obtain ⟨u'', ex, tr⟩ := hT { clearedOf b cl u with gpr := g }
      (by show W ≤ (clearedOf b cl u).sp.toNat; rw [(clearedOf_frame b cl u).2.2.1, ha.2.1]; exact hk.sp s hs)
    exact ⟨t, u, g, u'', he, ha, hq, hg, hgq, hgx, ex, tr⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, g, u'', he, ha, hq, hg, hgq, hgx, ex, tr⟩ := hrun s hs
    obtain ⟨-, -, fs, fm, -⟩ := clearedOf_frame b cl u
    refine ⟨((t ++ []) ++ []) ++ trf (clearedOf b cl u).sp, u'', ?_,
      ⟨fun q hq' => ?_, by rw [tr.sp]; exact fs.trans ha.2.1, fun w hw => ?_⟩, ?_⟩
    · exact Exec.seq (Exec.seq (Exec.seq he (clearCode_run hwf u)) (Exec.block hg)) ex
    · have h9 : q ≠ .x9 := by rintro rfl; simp [preserved] at hq'
      have h10 : q ≠ .x10 := by rintro rfl; simp [preserved] at hq'
      have h0 : q ≠ .x0 := by rintro rfl; simp [preserved] at hq'
      rw [tr.gpr]
      simp only [h9, h10, ↓reduceIte, hgq q h0]
      exact (clearedOf_gpr hwf u (preserved_not_all q hq')).trans (ha.1 q hq')
    · have h31 : w ≠ .v31 := by rintro rfl; simp [preservedV] at hw
      rw [tr.v]
      simp only [h31, ↓reduceIte]
      exact (clearedOf_lo hwf u (hi_of_preservedV w hw)).trans (ha.2.2 w hw)
    · refine hk.post s u u'' hs hq (fun a ha' => ?_) ?_
      · have ha'' : ¬ (a - (u.sp - BitVec.ofNat 64 W)).toNat < W := by rw [ha.2.1]; exact ha'
        rw [tr.mem]
        show lose (zeroG ((clearedOf b cl u).sp - BitVec.ofNat 64 W) _ (clearedOf b cl u).mem)
          ((clearedOf b cl u).sp - BitVec.ofNat 64 W) W _ a = u.mem a
        rw [fs, fm, lose_out ha'', zeroG_out range_ok _ ha'']
      · rw [tr.gpr]
        simp only [reduceCtorEq, ↓reduceIte]
        rw [hgx, clearedOf_gpr hwf u (by decide)]
  · cases e₁ with
    | seq a₁ b₁ =>
    cases e₂ with
    | seq a₂ b₂ =>
    cases a₁ with
    | seq a₁ r₁ =>
    cases a₂ with
    | seq a₂ r₂ =>
    cases a₁ with
    | seq c₁ l₁ =>
    cases a₂ with
    | seq c₂ l₂ =>
    obtain ⟨_, u₁, g₁, _, f₁, p₁, -, hg₁, -, -, x₁, -⟩ := hrun s₁ h₁
    obtain ⟨_, u₂, g₂, _, f₂, p₂, -, hg₂, -, -, x₂, -⟩ := hrun s₂ h₂
    obtain ⟨rfl, rfl⟩ := Exec.det c₁ f₁
    obtain ⟨rfl, rfl⟩ := Exec.det c₂ f₂
    obtain ⟨rfl, rfl⟩ := Exec.det (clearCode_run hwf _) l₁
    obtain ⟨rfl, rfl⟩ := Exec.det (clearCode_run hwf _) l₂
    cases r₁ with
    | block hr₁ =>
    cases r₂ with
    | block hr₂ =>
    rw [hg₁] at hr₁
    rw [hg₂] at hr₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr₂)
    have hfs : ∀ u, (clearedOf b cl u).sp = u.sp := fun u => (clearedOf_frame b cl u).2.2.1
    rw [(Exec.det b₁ x₁).1, (Exec.det b₂ x₂).1, hfs, hfs, p₁.2.1, p₂.2.1, hct _ _ _ _ _ _ h₁ h₂ hp c₁ c₂, hk.pub s₁ s₂ hp]

theorem Verified.scrubAll {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k W rb) :
    Verified target (scrubAll W rb cl c) k := by
  rw [scrubAll_eq hW]
  exact Verified.scrubAllT hwf h (tailOk_tail hW) hrb hk

/-- `Verified.scrubAll` for `4080 < W < 8176` bytes, zeroed by `scrubAllL`. -/
theorem Verified.scrubAllL {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k W rb) :
    Verified target (scrubAllL W rb cl c) k :=
  Verified.scrubAllT (b := false) hwf h (tailOk_l hW) hrb hk

open VG.AArch64.Scrub VG.AArch64.RTaintG VG.AArch64.RTaintF in
/-- `Verified.scrubAllT` for code without frames. -/
theorem Verified.scrubAllG0 {b : Bool} {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k 0 rb) :
    Verified target (VG.Impl.Scrub.AArch64.withRet rb (.seq c (clearCode b cl))) k := by
  obtain ⟨hcor, hct, hsat⟩ := h
  have hrun : ∀ s, k.pre s → ∃ t u g,
      Exec isa c s t u ∧ abiPreserved s u ∧ k.post s u ∧
      execBlock isa (retFix rb) (clearedOf b cl u) = some ({ clearedOf b cl u with gpr := g }, []) ∧
      (∀ q, q ≠ .x0 → g q = (clearedOf b cl u).gpr q) ∧ (g .x0).setWidth rb = ((clearedOf b cl u).gpr .x0).setWidth rb := by
    intro s hs
    obtain ⟨t, u, he, ha, hq⟩ := hcor s hs
    obtain ⟨g, hg, hgq, -, hgx⟩ := retFix_hi hrb (clearedOf b cl u)
    exact ⟨t, u, g, he, ha, hq, hg, hgq, hgx⟩
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, g, he, ha, hq, hg, hgq, hgx⟩ := hrun s hs
    obtain ⟨-, -, fs, fm, -⟩ := clearedOf_frame b cl u
    refine ⟨(t ++ []) ++ [], { clearedOf b cl u with gpr := g }, ?_,
      ⟨fun q hq' => ?_, fs.trans ha.2.1, fun w hw => ?_⟩, ?_⟩
    · exact Exec.seq (Exec.seq he (clearCode_run hwf u)) (Exec.block hg)
    · have h0 : q ≠ .x0 := by rintro rfl; simp [preserved] at hq'
      show g q = _
      rw [hgq q h0, clearedOf_gpr hwf u (preserved_not_all q hq')]; exact ha.1 q hq'
    · exact (clearedOf_lo hwf u (hi_of_preservedV w hw)).trans (ha.2.2 w hw)
    · refine hk.post s u _ hs hq (fun a _ => congrFun fm a) ?_
      show (g .x0).setWidth rb = _
      rw [hgx, clearedOf_gpr hwf u (by decide)]
  · cases e₁ with
    | seq a₁ r₁ =>
    cases e₂ with
    | seq a₂ r₂ =>
    cases a₁ with
    | seq c₁ l₁ =>
    cases a₂ with
    | seq c₂ l₂ =>
    obtain ⟨_, u₁, g₁, f₁, p₁, -, hg₁, -⟩ := hrun s₁ h₁
    obtain ⟨_, u₂, g₂, f₂, p₂, -, hg₂, -⟩ := hrun s₂ h₂
    obtain ⟨rfl, rfl⟩ := Exec.det c₁ f₁
    obtain ⟨rfl, rfl⟩ := Exec.det c₂ f₂
    obtain ⟨rfl, rfl⟩ := Exec.det (clearCode_run hwf _) l₁
    obtain ⟨rfl, rfl⟩ := Exec.det (clearCode_run hwf _) l₂
    cases r₁ with
    | block hr₁ =>
    cases r₂ with
    | block hr₂ =>
    rw [hg₁] at hr₁
    rw [hg₂] at hr₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr₁)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr₂)
    rw [hct _ _ _ _ _ _ h₁ h₂ hp c₁ c₂]

theorem scrubAll_zero (rb : Nat) (cl : Clear) (c : Prog isa) :
    scrubAll 0 rb cl c = withRet rb (.seq c (clearCode false cl)) := rfl

theorem scrubAllC_zero (rb : Nat) (cl : Clear) (c : Prog isa) :
    scrubAllC 0 rb cl c = withRet rb (.seq c (clearCode true cl)) := rfl

/-- `noResidue_scrubAll` for code without frames, which `scrubAll 0` runs
with no stack zeroed. -/
theorem noResidue_scrubAll0 {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c) (hv : Verified target c k) (hd : c.aarch64Depth = 0)
    (hdit : c.all (fun i => !i.writesDit) = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (scrubAll 0 rb cl c) k rb := by
  rw [scrubAll_zero]
  exact noResidue_scrubAllG0 hwf hkp hv hd hdit hrb

/-- `Verified.scrubAll` for code without frames, under `scrubAll 0`. -/
theorem Verified.scrubAll0 {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k 0 rb) :
    Verified target (VG.Impl.Scrub.AArch64.scrubAll 0 rb cl c) k := by
  rw [scrubAll_zero]
  exact Verified.scrubAllG0 hwf h hrb hk

/-! ## With the clears called

`scrubAllC` and `scrubAllLC`: as `scrubAll` and `scrubAllL`. -/

theorem Verified.scrubAllC {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k W rb) :
    Verified target (VG.Impl.Scrub.AArch64.scrubAllC W rb cl c) k := by
  rw [scrubAllC_eq hW]
  exact Verified.scrubAllT hwf h (tailOk_tail hW) hrb hk

theorem noResidue_scrubAllC {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : Verified target c k) (hW : 0 < W ∧ W < 4096 ∧ W % 16 = 0)
    (hsp : ∀ s, k.pre s → W ≤ s.sp.toNat) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : c.all (fun i => !i.writesDit) = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (VG.Impl.Scrub.AArch64.scrubAllC W rb cl c) k rb := by
  rw [scrubAllC_eq hW]
  exact noResidue_scrubAllT hwf hkp hv hW.2.2 (tailOk_tail hW) hsp hd hdit hsy hrb

/-- For code without frames. -/
theorem Verified.scrubAllC0 {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k 0 rb) :
    Verified target (VG.Impl.Scrub.AArch64.scrubAllC 0 rb cl c) k := by
  rw [scrubAllC_zero]
  exact Verified.scrubAllG0 hwf h hrb hk

theorem noResidue_scrubAllC0 {c : Prog isa} {k : Contract isa} {rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c) (hv : Verified target c k) (hd : c.aarch64Depth = 0)
    (hdit : c.all (fun i => !i.writesDit) = true) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (VG.Impl.Scrub.AArch64.scrubAllC 0 rb cl c) k rb := by
  rw [scrubAllC_zero]
  exact noResidue_scrubAllG0 hwf hkp hv hd hdit hrb

theorem Verified.scrubAllLC {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear} (hwf : cl.WF)
    (h : Verified target c k)
    (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0) (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) (hk : ScrubAllOk k W rb) :
    Verified target (VG.Impl.Scrub.AArch64.scrubAllLC W rb cl c) k :=
  Verified.scrubAllT (b := true) hwf h (tailOk_l hW) hrb hk

theorem noResidue_scrubAllLC {c : Prog isa} {k : Contract isa} {W rb : Nat} {cl : Clear}
    (hwf : cl.WF) (hkp : cl.Keeps c)
    (hv : Verified target c k) (hW : 4080 < W ∧ W < 8176 ∧ W % 16 = 0)
    (hsp : ∀ s, k.pre s → W ≤ s.sp.toNat) (hd : 16 * c.aarch64Depth ≤ W)
    (hdit : c.all (fun i => !i.writesDit) = true)
    (hsy : ∀ s₁ s₂, k.pub s₁ s₂ → ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hrb : rb = 0 ∨ rb = 32 ∨ rb = 64) :
    NoResidue (VG.Impl.Scrub.AArch64.scrubAllLC W rb cl c) k rb :=
  noResidue_scrubAllT (b := true) hwf hkp hv hW.2.2 (tailOk_l hW) hsp hd hdit hsy hrb

/-! ## Contracts that `Sig.contract` derives -/

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits}
  {wa : Bool} {stack : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

/-- `ScrubAllOk` of a contract whose arguments are all in registers, whose
stack holds the `W` bytes and whose postcondition reads the memory on return
only within the buffers. -/
theorem scrubAllOk_regs (hk : (sig.words abi.ptrBits).length ≤ 8) {W : Nat} (hW : 0 < W)
    (hWs : W ≤ stack)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) W (sig.retBits abi.ptrBits) where
  sp s hs := (RTaintF.scrubOk_regs (pre := pre) (post := post) (wa := wa) (leak := leak) hk hW hWs hpost).sp s hs
  post s u u' hs hq hm hx := by
    rw [post_regs hk] at hq ⊢
    rw [hx]
    refine hpost _ _ _ _ _ (regArgs_length sig s hk) (fun b hb a ha' => ?_) hq
    have hd := RTaintF.scrub_disjoint hk hW hWs hs b hb a ha'
    exact (hm a fun hlt => hd (show (a - (s.sp - BitVec.ofNat 64 W)).toNat + 1 ≤ W by omega)).symm
  pub s₁ s₂ hp := ((pub_regs hk).mp hp).1.1.1

/-- `scrubAllOk_regs` for a postcondition that reads the memory on return
only within the buffers given the precondition. -/
theorem scrubAllOk_regs_pre (hk : (sig.words abi.ptrBits).length ≤ 8) {W : Nat} (hW : 0 < W)
    (hWs : W ≤ stack)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) W (sig.retBits abi.ptrBits) where
  sp := RTaintG.sp_of_pre hk hW hWs
  post s u u' hs hq hm hx := by
    have hp := ((pre_regs hk).mp hs).2.2.2.2.2.2
    rw [post_regs hk] at hq ⊢
    rw [hx]
    refine hpost _ _ _ _ _ (regArgs_length sig s hk) hp (fun b hb a ha' => ?_) hq
    have hd := RTaintF.scrub_disjoint hk hW hWs hs b hb a ha'
    exact (hm a fun hlt => hd (show (a - (s.sp - BitVec.ofNat 64 W)).toNat + 1 ≤ W by omega)).symm
  pub s₁ s₂ hp := ((pub_regs hk).mp hp).1.1.1

/-- The `W ≤ stack` bytes below the stack pointer on entry are apart from the
buffers, for a signature with arguments on the stack too. -/
theorem args_disjoint {W : Nat} (hW : 0 < W) (hWs : W ≤ stack)
    {s : State} (hs : (sig.contract abi pre post wa stack leak).pre s) :
    ∀ b ∈ Sig.bufs sig.params (allArgs sig s), b.1.Disjoint ⟨s.sp - BitVec.ofNat 64 W, W⟩ := by
  intro b hb
  obtain ⟨-, hres, -⟩ := pre_args_imp (argsOk_of_pre hs) hs
  have hst : stackBelow s.sp stack = [⟨s.sp - BitVec.ofNat 64 stack, stack⟩] := by
    cases stack with
    | zero => omega
    | succ n => rfl
  have hr := hres ⟨s.sp - BitVec.ofNat 64 stack, stack⟩ (by rw [hst]; exact List.mem_singleton_self _) b hb
  exact hr.symm.sub_right (Offset.sub_below _ hWs (by omega))

/-- `scrubAllOk_regs` for a signature with arguments on the stack too
(`allArgs`): they are above the stack pointer, apart from the `W` bytes below
it, and the postcondition reads them from the memory on entry. -/
theorem scrubAllOk_args {W : Nat} (hW : 0 < W) (hWs : W ≤ stack)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) W (sig.retBits abi.ptrBits) where
  sp s hs := by
    obtain ⟨⟨h0, -⟩, -⟩ := pre_args_imp (argsOk_of_pre hs) hs
    rcases h0 with h0 | h0 <;> omega
  post s u u' hs hq hm hx := by
    have hA := argsOk_of_pre hs
    rw [post_args hA] at hq ⊢
    rw [hx]
    refine hpost _ _ _ _ _ (allArgs_length sig s) (fun b hb a ha' => ?_) hq
    have hd := args_disjoint hW hWs hs b hb a ha'
    exact (hm a fun hlt => hd (show (a - (s.sp - BitVec.ofNat 64 W)).toNat + 1 ≤ W by omega)).symm
  pub s₁ s₂ hp := by
    rcases args_cases sig with h | h
    · simp only [Sig.contract, h] at hp
    · exact pub_args_sp h hp

/-- `scrubAllOk_args` with no stack zeroed, for code without frames. -/
theorem scrubAllOk_args0
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) 0 (sig.retBits abi.ptrBits) where
  sp _ _ := Nat.zero_le _
  post s u u' hs hq hm hx := by
    have hA := argsOk_of_pre hs
    rw [post_args hA] at hq ⊢
    rw [hx]
    exact hpost _ _ _ _ _ (allArgs_length sig s) (fun _ _ a _ => (hm a (Nat.not_lt_zero _)).symm) hq
  pub s₁ s₂ hp := by
    rcases args_cases sig with h | h
    · simp only [Sig.contract, h] at hp
    · exact pub_args_sp h hp

/-- `scrubAllOk_args` over the whole stack, whatever its size. -/
theorem scrubAllOk_args_any
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) stack (sig.retBits abi.ptrBits) := by
  cases stack with
  | zero => exact scrubAllOk_args0 hpost
  | succ n => exact scrubAllOk_args (Nat.succ_pos n) (Nat.le_refl _) hpost

/-- `scrubAllOk_args_any` for a postcondition that reads the memory on return
only within the buffers given the precondition. -/
theorem scrubAllOk_args_pre_any
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      Curry.apply (sig.words abi.ptrBits) pre vs m →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) stack (sig.retBits abi.ptrBits) where
  sp s hs := by
    obtain ⟨⟨h0, -⟩, -⟩ := pre_args_imp (argsOk_of_pre hs) hs
    rcases h0 with h0 | h0 <;> omega
  post s u u' hs hq hm hx := by
    have hA := argsOk_of_pre hs
    have hp := (pre_args_imp hA hs).2.2
    rw [post_args hA] at hq ⊢
    rw [hx]
    refine hpost _ _ _ _ _ (allArgs_length sig s) hp (fun b hb a ha' => ?_) hq
    cases stack with
    | zero => exact (hm a (Nat.not_lt_zero _)).symm
    | succ n =>
      have hd := args_disjoint (Nat.succ_pos n) (Nat.le_refl _) hs b hb a ha'
      exact (hm a fun hlt => hd (show (a - (s.sp - BitVec.ofNat 64 (n + 1))).toNat + 1 ≤ n + 1 by omega)).symm
  pub s₁ s₂ hp := by
    rcases args_cases sig with h | h
    · simp only [Sig.contract, h] at hp
    · exact pub_args_sp h hp

/-- `scrubAllOk_regs` with no stack zeroed, for code without frames. -/
theorem scrubAllOk_regs0 (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) 0 (sig.retBits abi.ptrBits) where
  sp _ _ := Nat.zero_le _
  post s u u' _ hq hm hx := by
    rw [post_regs hk] at hq ⊢
    rw [hx]
    exact hpost _ _ _ _ _ (regArgs_length sig s hk) (fun _ _ a _ => (hm a (Nat.not_lt_zero _)).symm) hq
  pub s₁ s₂ hp := ((pub_regs hk).mp hp).1.1.1

/-- `ScrubAllOk` under the calling convention with tables of constants. -/
theorem scrubAllOk_consts {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (hk : (sig.words abi.ptrBits).length ≤ 8) {W : Nat} (hW : 0 < W) (hWs : W ≤ stack)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak) W
      (sig.retBits abi.ptrBits) where
  sp s hs := (scrubAllOk_regs (pre := pre) (post := post) (wa := wa) (leak := leak) hk hW hWs hpost).sp
    (stripConsts (c₀ :: cs) s) (pre_consts.mp hs).1
  post s u u' hs hq hm hx := by
    have e : ∀ v, (sig.contract abi pre post wa stack leak).post s v ↔
        (sig.contract abi pre post wa stack leak).post (stripConsts (c₀ :: cs) s) v := fun v => by
      rw [post_regs hk, post_regs hk]; rfl
    exact post_consts.mpr ((e u').mpr
      ((scrubAllOk_regs (pre := pre) (post := post) (wa := wa) (leak := leak) hk hW hWs hpost).post
        _ u u' (pre_consts.mp hs).1 ((e u).mp (post_consts.mp hq)) hm hx))
  pub s₁ s₂ hp := (scrubAllOk_regs (pre := pre) (post := post) (wa := wa) (leak := leak) hk hW hWs
    hpost).pub s₁ s₂ (pub_consts.mp hp).1


/-- `scrubAllOk_consts` with no stack zeroed, for code without frames. -/
theorem scrubAllOk_consts0 {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak) 0
      (sig.retBits abi.ptrBits) where
  sp s hs := (scrubAllOk_regs0 (pre := pre) (post := post) (wa := wa) (leak := leak) hk hpost).sp
    (stripConsts (c₀ :: cs) s) (pre_consts.mp hs).1
  post s u u' hs hq hm hx := by
    have e : ∀ v, (sig.contract abi pre post wa stack leak).post s v ↔
        (sig.contract abi pre post wa stack leak).post (stripConsts (c₀ :: cs) s) v := fun v => by
      rw [post_regs hk, post_regs hk]; rfl
    exact post_consts.mpr ((e u').mpr
      ((scrubAllOk_regs0 (pre := pre) (post := post) (wa := wa) (leak := leak) hk hpost).post
        _ u u' (pre_consts.mp hs).1 ((e u).mp (post_consts.mp hq)) hm hx))
  pub s₁ s₂ hp := (scrubAllOk_regs0 (pre := pre) (post := post) (wa := wa) (leak := leak) hk
    hpost).pub s₁ s₂ (pub_consts.mp hp).1


/-- `ScrubAllOk` over the whole stack, whatever its size: `scrubAllOk_regs0`
if it is 0, `scrubAllOk_regs` otherwise. -/
theorem scrubAllOk_any (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract abi pre post wa stack leak) stack (sig.retBits abi.ptrBits) := by
  cases stack with
  | zero => exact scrubAllOk_regs0 hk hpost
  | succ n => exact scrubAllOk_regs hk (Nat.succ_pos n) (Nat.le_refl _) hpost

/-- `scrubAllOk_any` under the calling convention with tables of constants. -/
theorem scrubAllOk_consts_any {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (hk : (sig.words abi.ptrBits).length ≤ 8)
    (hpost : ∀ vs m m₁ m₂ r, vs.length = (sig.words abi.ptrBits).length →
      (∀ b ∈ Sig.bufs sig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
      Curry.apply (sig.words abi.ptrBits) post vs m m₁ r →
        Curry.apply (sig.words abi.ptrBits) post vs m m₂ r) :
    ScrubAllOk (sig.contract (abi.withConsts (c₀ :: cs)) pre post wa stack leak) stack
      (sig.retBits abi.ptrBits) := by
  cases stack with
  | zero => exact scrubAllOk_consts0 hk hpost
  | succ n => exact scrubAllOk_consts hk (Nat.succ_pos n) (Nat.le_refl _) hpost
end

/-! ## Tables of functions -/

section
variable {A : Abi isa} {sig : Sig} {t : String × List FnTable} {ts : List (String × List FnTable)}
  {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

theorem pre_of_tables {s : State} (h : (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak).pre s) :
    (sig.contract A pre post wa stack leak).pre s := by
  revert h
  simp only [Sig.contract, Abi.withTables]
  split
  · exact id
  · exact fun h => ⟨h.1.1, h.2⟩

theorem pub_of_tables {s₁ s₂ : State}
    (h : (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak).pub s₁ s₂) :
    (sig.contract A pre post wa stack leak).pub s₁ s₂ := by
  revert h
  simp only [Sig.contract, Abi.withTables]
  split
  · exact id
  · cases leak with
    | none => exact fun h => ⟨h.1.1, h.2⟩
    | some f => exact fun h => ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- `ScrubAllOk` under a calling convention with tables of functions, from
`ScrubAllOk` under the convention without them: the tables only add to what
the precondition requires and to what two runs agree on. -/
theorem scrubAllOk_tables {W rb : Nat} (hk : ScrubAllOk (sig.contract A pre post wa stack leak) W rb) :
    ScrubAllOk (sig.contract (A.withTables sig (t :: ts)) pre post wa stack leak) W rb where
  sp s hs := hk.sp s (pre_of_tables hs)
  post s u u' hs hq hm hx := hk.post s u u' (pre_of_tables hs) hq hm hx
  pub s₁ s₂ hp := hk.pub s₁ s₂ (pub_of_tables hp)

end

/-! ## Registering scrubbed code -/

/-- The functions the tables `ts` name. -/
def tableFns (ts : List (String × List FnTable)) : List String := ts.flatMap fun t => t.2.flatMap (·.fns)

/-- The code calls indirectly only the functions of the tables `ts`, whose
addresses two runs agree on (`tables_pub_syms`). -/
def tablesCall (c : Prog isa) (ts : List (String × List FnTable)) : Bool :=
  (inames c).all fun f => decide (f ∈ tableFns ts)

theorem contract_pub {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
    {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {s₁ s₂ : State}
    (h : (sig.contract A pre post wa stack leak).pub s₁ s₂) : A.pub s₁ s₂ := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  · cases leak with
    | none => exact h.1
    | some f => exact h.1.1

/-- The functions of the tables have the same addresses in two runs that
agree on what is public. -/
theorem tables_pub_syms {A : Abi isa} {sig : Sig} {ts : List (String × List FnTable)}
    {s₁ s₂ : State} (h : (A.withTables sig ts).pub s₁ s₂) :
    ∀ f ∈ tableFns ts, s₁.syms f = s₂.syms f := by
  intro f hf
  cases ts with
  | nil => simp [tableFns] at hf
  | cons t ts => exact h.2.1 f hf

theorem tablesCall_syms {api : Api} {r : Unscrubbed api target} (h : tablesCall r.code r.tables = true) :
    ∀ s₁ s₂, r.contract.pub s₁ s₂ → ∀ n ∈ inames r.code, s₁.syms n = s₂.syms n := by
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  intro s₁ s₂ hp n hn
  rw [e] at hp
  have := List.all_eq_true.mp h n hn
  simp only [decide_eq_true_eq] at this
  exact tables_pub_syms (contract_pub hp) n this

/-- The result's bits of `r`'s function. -/
abbrev retBitsOf {api : Api} (r : Unscrubbed api target) : Nat :=
  api.sig.retBits ((abi.withConsts r.consts).withTables api.sig r.tables).ptrBits

/-! ## A choice on entry between two functions without residue -/

/-- A straight-line block `b` that decides a condition from public data, then
a cold branch (`Code.iteCold c c₁ c₂`) to code returning without residue
under `k₁` when it holds and under `k₂` when not, returns without residue
under `k`: from `k`'s precondition the block leaves the precondition of the
branch it takes, and two runs that agree outside the buffers, with the same
public data, take the same branch and still agree, with the same public data
of the branch's contract (as `Verified.entryBranch`). The block leaves the
unknowns as they were (`execBlock_unknowns`). -/
theorem noResidue_entryBranch {b : List Instr} {c : isa.Cond} {c₁ c₂ : Prog isa}
    {k k₁ k₂ : Contract isa} {p : State → Bool} {rb : Nat}
    (h₁ : NoResidue c₁ k₁ rb) (h₂ : NoResidue c₂ k₂ rb)
    (hb : ∀ s u t, k.pre s → execBlock isa b s = some (u, t) → isa.eval c u = some (p s) ∧
      (p s = true → k₁.pre u) ∧ (p s = false → k₂.pre u))
    (hpub : ∀ s s' u u' t t', k.pre s → k.pre s' → k.pub s s' → Outside 0 s s' →
      execBlock isa b s = some (u, t) → execBlock isa b s' = some (u', t') →
      p s = p s' ∧ Outside 0 u u' ∧ (p s = true → k₁.pub u u') ∧ (p s = false → k₂.pub u u')) :
    NoResidue (.seq (.block b) (Code.iteCold c c₁ c₂)) k rb := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hq ho hu e₁ e₂
  cases e₁ with
  | seq a₁ i₁ =>
  cases e₂ with
  | seq a₂ i₂ =>
  have x₁ := Exec.block_eq (T := AArch64.target) a₁
  have x₂ := Exec.block_eq (T := AArch64.target) a₂
  obtain ⟨-, hu₁, -⟩ := execBlock_unknowns x₁ x₁
  obtain ⟨-, hu₂, -⟩ := execBlock_unknowns x₂ x₂
  obtain ⟨ec₁, k11, k12⟩ := hb _ _ _ p₁ x₁
  obtain ⟨ec₂, k21, k22⟩ := hb _ _ _ p₂ x₂
  obtain ⟨ep, ho', pb1, pb2⟩ := hpub _ _ _ _ _ _ p₁ p₂ hq ho x₁ x₂
  have hu' : _ := hu₁.trans (hu.trans hu₂.symm)
  have i₁ := Exec.iteCold_iff.mp i₁
  have i₂ := Exec.iteCold_iff.mp i₂
  cases hp : p s₁
  · have hp' : p s₂ = false := ep ▸ hp
    cases i₁ with
    | iteT hc _ => rw [ec₁, hp] at hc; cases hc
    | iteF _ r₁ =>
      cases i₂ with
      | iteT hc _ => rw [ec₂, hp'] at hc; cases hc
      | iteF _ r₂ => exact h₂ _ _ _ _ _ _ (k12 hp) (k22 hp') (pb2 hp) ho' hu' r₁ r₂
  · have hp' : p s₂ = true := ep ▸ hp
    cases i₁ with
    | iteF hc _ => rw [ec₁, hp] at hc; cases hc
    | iteT _ r₁ =>
      cases i₂ with
      | iteF hc _ => rw [ec₂, hp'] at hc; cases hc
      | iteT _ r₂ => exact h₁ _ _ _ _ _ _ (k11 hp) (k21 hp') (pb1 hp) ho' hu' r₁ r₂

end VG.AArch64.Scrub
