module
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.TCB.AArch64.Target
public import VerifiedGarbage.Impl.Scrub.AArch64.Writes

import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce

/-! Vector register preservation, including through calls and stack frames. -/

@[expose] public section

namespace VG.AArch64

theorem VOp.eval_dst {op : VOp} {s : State} {d : VReg} {v : BitVec 128}
    (h : op.eval s = some (d, v)) : d = op.dst := by
  cases op
  case dup a _ _ =>
    cases a <;> simp only [reduceVOpEval] at h <;> exact (Prod.mk.inj (Option.some.inj h)).1.symm
  case ins a _ _ _ =>
    cases a <;> simp only [reduceVOpEval] at h <;>
    exact (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.mp h).2)).1.symm
  case sqdmulh =>
    simp only [reduceVOpEval] at h
    split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    exact h.1.symm
  case dupS | dupE | insE | shift | ext | tblN | xar | xarS | mulH | mulHE | addv | uaddlv | sm3tt =>
    exact (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.mp h).2)).1.symm
  all_goals exact (Prod.mk.inj (Option.some.inj h)).1.symm

theorem vclobbers_of_vdstOf {i : Instr} {r : VReg} (h : vdstOf i = some r) : vclobbers i r = true := by
  unfold vclobbers
  split
  · simp only [vdstOf, Option.some.injEq] at h
    simp [h]
  · simp [h]

theorem vclobbers_of_none {i : Instr} (h : vdstOf i = none) (r : VReg) : vclobbers i r = false := by
  unfold vclobbers
  split
  · cases h
  · rw [h]; rfl

theorem vclobbers_of_isNone {i : Instr} (h : (vdstOf i).isNone = true) (r : VReg) : vclobbers i r = false :=
  vclobbers_of_none (Option.isNone_iff_eq_none.mp h) r

theorem vdstOf_ne_of_vclobbers {i : Instr} {r : VReg} (h : vclobbers i r = false) : vdstOf i ≠ some r :=
  fun e => by rw [vclobbers_of_vdstOf e] at h; cases h

theorem exec_vec {i : Instr} {r : VReg} {s s' : State}
    (hi : vclobbers i r = false) (h : exec i s = some s') : s'.v r = s.v r := by
  have hcl := hi
  replace hi := vdstOf_ne_of_vclobbers hi
  cases i with
  | str sz t n off | strb t n off | strq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, State.store] at h
    obtain ⟨a, -, h⟩ := h
    split at h <;> cases h; rfl
  | strSp t off =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [State.store] at h
    split at h <;> cases h; rfl
  | ldr sz t n off | ldrb t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    rfl
  | ldrq t n off =>
    simp only [reduceExec, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, -, v, -, rfl⟩ := h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, ht, ite_false]
  | ldrqTbl t n off name ws =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    cases h
    have ht : r ≠ t := fun e => hi (by simp [vdstOf, e])
    simp only [State.setV, ht, ite_false]
  | vop op =>
    simp only [reduceExec, Option.map_eq_some_iff] at h
    obtain ⟨⟨d, v⟩, hd, rfl⟩ := h
    have ht : r ≠ d := fun e => hi (by simp [vdstOf, ← VOp.eval_dst hd, e])
    simp only [State.setV, ht, ite_false]
  | ldrSp t off =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | ccmp sz n imm nzcv cond =>
    simp only [reduceExec] at h
    split at h <;> [skip; cases h]
    simp only [Option.some.injEq] at h; subst h
    split <;> rfl
  | push _ | pop _ | alloc _ | free _ | blr _ => simp only [reduceExec, reduceCtorEq] at h
  | ldp t1 t2 n off => obtain ⟨_, _, rfl⟩ := exec_ldp_eq h; rfl
  | stp t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stp_eq h; rfl
  | ldpq t1 t2 n off =>
    obtain ⟨_, _, rfl⟩ := exec_ldpq_eq h
    simp only [vclobbers, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hcl
    simp only [State.setV, hcl.1, hcl.2, ite_false]
  | stpq t1 t2 n off => obtain ⟨_, rfl⟩ := exec_stpq_eq h; rfl
  | logicRor _ _ _ _ _ _ | bicRor _ _ _ _ _ | extr _ _ _ _ _ | addSp _ _ | addImm _ _ _ _
  | subImm _ _ _ _ | ror _ _ _ _ | lsr _ _ _ _ | lsl _ _ _ _ | movz _ _ _ _ | movn _ _ _ _ | movk _ _ _ _
  | umov _ _ _ _ | ldrTbl _ _ _ _ _ _ =>
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h; obtain rfl := Option.some.inj h; rfl
  | _ => obtain rfl := Option.some.inj h; rfl

theorem execBlock_vec {is : List Instr} {r : VReg} {s s' : State} {t : List Leak}
    (hc : ∀ i ∈ is, vclobbers i r = false) (h : execBlock isa is s = some (s', t)) :
    s'.v r = s.v r := by
  induction is generalizing s t with
  | nil => simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]
  | cons i is ih =>
    simp only [execBlock] at h
    split at h
    · cases h
    · rename_i s₁ he
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨s₂, t₂, h2, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [ih (fun i hi => hc i (List.mem_cons_of_mem _ hi)) h2,
        exec_vec (hc i (List.mem_cons_self ..)) he]

theorem call_vec {s s' : State} (h : isa.call s = some s') : s'.v = s.v := by
  simp only [isa, call, Option.some.injEq] at h
  subst h; rfl

theorem push_vec {i : Instr} {s s' : State} (h : isa.push i s = some s') : s'.v = s.v := by
  cases i <;> simp only [isa, push, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

theorem pop_vec {i : Instr} {s₁ s₂ s' : State} (h : isa.pop i s₁ s₂ = some s') :
    s'.v = s₂.v := by
  cases i <;> simp only [isa, pop, reduceCtorEq] at h
  all_goals split at h <;> cases h
  all_goals rfl

/-- An unwritten vector register keeps its entire value through all control flow. -/
theorem Exec.vec {c : Prog isa} {r : VReg} (hc : ∀ i ∈ instrs c, vclobbers i r = false)
    {s s' : State} {t : List Leak} (h : Exec isa c s t s') : s'.v r = s.v r := by
  induction h with
  | icall _ hc₁ _ hr ih => rw [ret_eq hr, ih (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))), call_vec hc₁]
  | icallNext _ _ _ ih => exact ih (fun i hi => hc i (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
  | block h => exact execBlock_vec hc h
  | seq _ _ ih₁ ih₂ =>
    rw [ih₂ (fun i hi => hc i (List.mem_append_right _ hi)),
      ih₁ (fun i hi => hc i (List.mem_append_left _ hi))]
  | iteT _ _ ih => exact ih (fun i hi => hc i (List.mem_append_left _ hi))
  | iteF _ _ ih => exact ih (fun i hi => hc i (List.mem_append_right _ hi))
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => rw [ih₂ hc, ih₁ hc]
  | call hc₁ _ hr ih => rw [ret_eq hr, ih hc, call_vec hc₁]
  | frame hp _ hq ih =>
    rw [pop_vec hq, ih (fun i hi => hc i (by simp [instrs, hi])), push_vec hp]

/-- Whether the calling convention preserves nothing of `v`. -/
def callerV : VReg → Bool
  | .v8 | .v9 | .v10 | .v11 | .v12 | .v13 | .v14 | .v15 => false
  | _ => true

/-- Fast syntactic check: the instruction does not write a callee-saved vector. -/
def keepsV (i : Instr) : Bool :=
  match i with
  | .ldpq t1 t2 _ _ => callerV t1 && callerV t2
  | _ =>
    match vdstOf i with
    | some .v8 | some .v9 | some .v10 | some .v11
    | some .v12 | some .v13 | some .v14 | some .v15 => false
    | _ => true

theorem keepsV_of_none {i : Instr} (h : vdstOf i = none) : keepsV i = true := by
  unfold keepsV
  split
  · cases h
  · rw [h]

theorem keepsV_ne {i : Instr} (h : keepsV i = true) {r : VReg} (hr : r ∈ preservedV) :
    vclobbers i r = false := by
  unfold keepsV at h
  unfold vclobbers
  split at h
  · rename_i t1 t2 _ _
    simp only [Bool.and_eq_true] at h
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    constructor <;> rintro rfl <;> cases r <;> simp_all [preservedV, callerV]
  · rename_i hp
    split
    · exact absurd rfl (hp _ _ _ _)
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e] at h
    cases r <;> simp_all [preservedV]

/-- Existing code that never writes v8–v15 preserves their low 64 bits.
The certificate checks all instructions, including callees and frames. -/
theorem Exec.preservedV {c : Prog isa} {s s' : State} {t : List Leak}
    (h : Exec isa c s t s') (hc : c.allInstrs keepsV = true := by decide +kernel) :
    ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  intro r hr
  rw [Exec.vec (fun i hi => keepsV_ne (List.all_eq_true.mp
    ((Code.allInstrs_eq keepsV c) ▸ hc) i hi) hr) h]

/-- Carry a low-half vector preservation fact beside any postcondition. -/
theorem WP.preservedV {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s Q) (hc : c.allInstrs keepsV = true := by decide +kernel) :
    WP isa c s fun s' => Q s' ∧
      ∀ r ∈ preservedV, (s'.v r).extractLsb' 0 64 = (s.v r).extractLsb' 0 64 := by
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, hq, Exec.preservedV he hc⟩

/-- The GPR and stack part of the ABI, useful for intermediate proof stages.
An exported Verified proof still requires the complete ABI, including vectors. -/
def GprAbi (s s' : State) : Prop :=
  (∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp

/-- Add the SIMD ABI obligation to an existing GPR/stack correctness proof. -/
theorem WP.withPreservedV {c : Prog isa} {s : State} {Q : State → Prop}
    (h : WP isa c s fun s' =>
      ((∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp) ∧ Q s')
    (hc : c.allInstrs keepsV = true := by decide +kernel) :
    WP isa c s fun s' => abiPreserved s s' ∧ Q s' := by
  obtain ⟨t, s', he, ⟨hg, hsp⟩, hq⟩ := h
  exact ⟨t, s', he, ⟨hg, hsp, Exec.preservedV he hc⟩, hq⟩

end VG.AArch64
