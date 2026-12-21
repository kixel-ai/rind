module

public import VerifiedGarbage.Impl.CallLink.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.Call
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.AArch64.Exec
public import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

-- separate module: a framework rule for the ciphers' shared block functions.

/-!
# Calls that keep the link in a register, on AArch64

A call of a leaf (`viaReg`, `viaVec`, `Impl/CallLink/AArch64.lean`) runs the
leaf's code from a state with the link in the register, and the linkage
registers unknown (`viaReg_wp`, `viaVec_wp`), and keeps `x30`
(`viaReg_keeps_link`, `viaVec_keeps_link`).
-/

@[expose] public section

namespace VG.AArch64.CallLink

open VG VG.AArch64.RegUpd VG.Impl.CallLink.AArch64

/-- A leaf writes neither the link nor the registers `rs`. -/
def Leaf (rs : List Reg) (c : Prog isa) : Prop :=
  c.noCalls = true ∧ c.allInstrs (fun i => (Reg.x30 :: rs).all fun r => !clobbers i r) = true

theorem leaf_gpr {rs : List Reg} {c : Prog isa} (h : Leaf rs c) {r : Reg} (hr : r ∈ Reg.x30 :: rs)
    {s s' : State} {t : List Leak} (e : Exec isa c s t s') : s'.gpr r = s.gpr r := by
  obtain hc := h.2
  rw [Code.allInstrs_eq] at hc
  refine Exec.gpr (fun i hi => ?_) e (.inl h.1)
  simpa using List.all_eq_true.mp (List.all_eq_true.mp hc i hi) r hr

/-- A call of a leaf, from its code's execution. -/
theorem WP.callLeaf {rs : List Reg} {name : String} {c : Prog isa} (hl : Leaf rs c) {s : State}
    {Q : State → Prop} (h : WP isa c s.callEntry Q) :
    WP isa (.call name c) s fun u => Q u ∧ ∀ r ∈ rs, r ∉ linkRegs → u.gpr r = s.gpr r := by
  obtain ⟨t, u, e, q⟩ := h
  obtain g : ∀ r ∈ Reg.x30 :: rs, u.gpr r = s.callEntry.gpr r := fun r hr => leaf_gpr hl hr e
  obtain ret : isa.ret s.callEntry u = some u := by
    simp only [isa, VG.AArch64.ret, g .x30 List.mem_cons_self, ↓reduceIte]
  exact ⟨_, u, Exec.call (call_callEntry s) e ret, q, fun r hr hn =>
    (g r (List.mem_cons_of_mem _ hr)).trans (State.callEntry_gpr s hn)⟩

theorem run_mov (s : State) (d n : Reg) :
    runBlock isa [.addImm .x d n 0] s = some (s.write .x d (s.gpr n)) := by
  simp only [runBlock_cons, exec_addImm_x (by decide : 0 < 4096), State.read, BitVec.setWidth_eq,
    BitVec.add_zero, runStep_some, runBlock_nil]

theorem run_dup (s : State) (v : VReg) (r : Reg) :
    runBlock isa [.vop (.dup .d2 v r)] s = some (s.setV v (ofVDwords (s.gpr r) (s.gpr r))) := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.eval, Option.map_some]

theorem run_umov (s : State) (r : Reg) (v : VReg) :
    runBlock isa [.umov .x r v 0] s = some (s.write .x r ((s.v v).extractLsb' 0 64)) := by
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, Size.bits, Nat.zero_mul, Nat.mul_zero,
    show (0 : Nat) < 128 by decide, ite_true]

theorem ofVDwords_low (x : BitVec 64) : (ofVDwords x x).extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofVDwords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
    Nat.zero_add, ite_true]

theorem viaReg_wp {r : Reg} {name : String} {c : Prog isa} (hl : Leaf [r] c) (hr : r ∉ linkRegs)
    {s : State} {Q P : State → Prop}
    (h : WP isa c (s.write .x r (s.gpr .x30)).callEntry Q)
    (hQ : ∀ u, Q u → P (u.write .x .x30 (s.gpr .x30))) : WP isa (viaReg r name c) s P := by
  refine WP.seq (WP.of_runBlock ⟨_, run_mov s r .x30, ?_⟩)
  refine WP.seq (WP.mono (WP.callLeaf hl h) fun u ⟨q, g⟩ => ?_)
  refine WP.of_runBlock ⟨_, run_mov u .x30 r, ?_⟩
  rw [g r (List.mem_singleton_self _) hr, gpr_write_self, BitVec.setWidth_eq]
  exact hQ u q

theorem viaVec_wp {v : VReg} {name : String} {c : Prog isa} (hl : Leaf [] c)
    (hv : c.allInstrs (fun i => !vclobbers i v) = true)
    {s : State} {Q P : State → Prop}
    (h : WP isa c (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry Q)
    (hQ : ∀ u, Q u → P (u.write .x .x30 (s.gpr .x30))) : WP isa (viaVec v name c) s P := by
  refine WP.seq (WP.of_runBlock ⟨_, run_dup s v .x30, ?_⟩)
  obtain h' : WP isa c (s.setV v (ofVDwords (s.gpr .x30) (s.gpr .x30))).callEntry
      fun u => Q u ∧ u.v v = ofVDwords (s.gpr .x30) (s.gpr .x30) := by
    obtain ⟨t, u, e, q⟩ := h
    rw [Code.allInstrs_eq] at hv
    refine ⟨t, u, e, q, ?_⟩
    rw [Exec.vec (fun i hi => by simpa using List.all_eq_true.mp hv i hi) e, State.callEntry_v, v_setV_self]
  refine WP.seq (WP.mono (WP.callLeaf hl h') fun u ⟨⟨q, hu⟩, _⟩ => ?_)
  refine WP.of_runBlock ⟨_, run_umov u .x30 v, ?_⟩
  rw [hu, ofVDwords_low]
  exact hQ u q

/-- What a block ends in, from its run. -/
theorem of_run {p : List Instr} {s u s' : State} {t : List Leak} (h : runBlock isa p s = some u)
    (e : Exec isa (.block p) s t s') : s' = u := by
  obtain ⟨t', u', e', hu⟩ : WP isa (.block p) s (fun x => x = u) := WP.of_runBlock ⟨u, h, rfl⟩
  rw [← hu]
  exact (Exec.det e e').2

theorem viaReg_keeps_link {r : Reg} {name : String} {c : Prog isa}
    (hc : c.allInstrs (fun i => !clobbers i r) = true) (hr : r ∉ linkRegs)
    (s : State) (t : List Leak) (s' : State) (h : Exec isa (viaReg r name c) s t s') :
    s'.gpr .x30 = s.gpr .x30 := by
  cases h with
  | seq hA hR =>
    cases hR with
    | seq hC hB =>
      rw [Code.allInstrs_eq] at hc
      obtain g := Exec.gpr (fun i hi => by simpa using List.all_eq_true.mp hc i hi) hC (.inr hr)
      rw [of_run (run_mov _ _ _) hB, gpr_write_self, BitVec.setWidth_eq, g,
        of_run (run_mov _ _ _) hA, gpr_write_self, BitVec.setWidth_eq]

theorem viaVec_keeps_link {v : VReg} {name : String} {c : Prog isa}
    (hc : c.allInstrs (fun i => !vclobbers i v) = true)
    (s : State) (t : List Leak) (s' : State) (h : Exec isa (viaVec v name c) s t s') :
    s'.gpr .x30 = s.gpr .x30 := by
  cases h with
  | seq hA hR =>
    cases hR with
    | seq hC hB =>
      rw [Code.allInstrs_eq] at hc
      obtain g := Exec.vec (c := .call name c) (fun i hi => by simpa using List.all_eq_true.mp hc i hi) hC
      rw [of_run (run_umov _ _ _) hB, gpr_write_self, BitVec.setWidth_eq, g,
        of_run (run_dup _ _ _) hA, v_setV_self, ofVDwords_low]

/-- A call that keeps the link in a register its callee does not write. -/
noncomputable def linkCall : Prog isa → Bool
  | .seq (.block [.addImm .x r .x30 0]) (.seq (.call _ b) (.block [.addImm .x .x30 q 0])) =>
    r == q && !linkRegs.contains r && b.allInstrs (fun i => !clobbers i r)
  | .seq (.block [.vop (.dup .d2 v .x30)]) (.seq (.call _ b) (.block [.umov .x .x30 w 0])) =>
    v == w && b.allInstrs (fun i => !vclobbers i v)
  | _ => false

/-- The code keeps `x30`: no instruction writes it, but around calls that
keep it in a register (`linkCall`). -/
noncomputable def linkSafe : Prog isa → Bool
  | .block is => is.all fun i => !clobbers i .x30
  | .seq a b => linkCall (.seq a b) || (linkSafe a && linkSafe b)
  | .ite _ a b => linkSafe a && linkSafe b
  | .loop b _ => linkSafe b
  | _ => false

kernel_fn linkSafe

theorem linkCall_keeps {c : Prog isa} (hc : linkCall c = true) {s : State} {t : List Leak} {s' : State}
    (h : Exec isa c s t s') : s'.gpr .x30 = s.gpr .x30 := by
  unfold linkCall at hc
  split at hc
  · rename_i r n b q
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨rfl, hr⟩, hb⟩ := hc
    exact viaReg_keeps_link hb hr s t s' h
  · rename_i v n b w
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, hb⟩ := hc
    exact viaVec_keeps_link hb s t s' h
  · cases hc

theorem linkSafe_keeps {c : Prog isa} (hc : linkSafe c = true) {s : State} {t : List Leak} {s' : State}
    (h : Exec isa c s t s') : s'.gpr .x30 = s.gpr .x30 := by
  induction h with
  | block e =>
    simp only [linkSafe] at hc
    exact Exec.gpr (c := .block _) (fun i hi => by simpa using List.all_eq_true.mp hc i hi) (.block e) (.inl rfl)
  | seq h₁ h₂ ih₁ ih₂ =>
    simp only [linkSafe, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | hc
    · exact linkCall_keeps hc (.seq h₁ h₂)
    · exact (ih₂ hc.2).trans (ih₁ hc.1)
  | iteT _ _ ih => simp only [linkSafe, Bool.and_eq_true] at hc; exact ih hc.1
  | iteF _ _ ih => simp only [linkSafe, Bool.and_eq_true] at hc; exact ih hc.2
  | loopExit _ _ ih => exact ih hc
  | loopNext _ _ _ ih₁ ih₂ => exact (ih₂ hc).trans (ih₁ hc)
  | _ => cases hc

/-- Adds that `x30` is kept, for code that calls. -/
theorem WP.keepLink {c : Prog isa} (hc : linkSafe c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ ∀ r ∈ [Reg.x30], s'.gpr r = s.gpr r :=
  let ⟨t, s', e, q⟩ := h
  ⟨t, s', e, q, fun r hr => by rw [List.mem_singleton.mp hr]; exact linkSafe_keeps hc e⟩

/-- `WP.gprs` with the registers `rs` that no instruction of the code writes,
and `x30`, for code that calls. -/
theorem WP.gprsLink {c : Prog isa} (hc : linkSafe c = true) {rs : List Reg}
    (hg : c.allInstrs (fun i => rs.all fun r => !clobbers i r) = true) (hl : ∀ r ∈ rs, r ∉ linkRegs)
    {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun s' => Q s' ∧ ∀ r, r = .x30 ∨ r ∈ rs → s'.gpr r = s.gpr r := by
  obtain ⟨t, s', e, q⟩ := h
  rw [Code.allInstrs_eq] at hg
  refine ⟨t, s', e, q, fun r hr => ?_⟩
  rcases hr with rfl | hr
  · exact linkSafe_keeps hc e
  · refine Exec.gpr (fun i hi => ?_) e (.inr (hl r hr))
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hg i hi) r hr

/-- `WP.gprsLink` with every callee-saved register. -/
theorem WP.preservedLink {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q)
    (hg : c.allInstrs (fun i => (preserved.filter (· != .x30)).all fun r => !clobbers i r) = true)
    (hc : linkSafe c = true) : WP isa c s fun s' => Q s' ∧ ∀ r ∈ preserved, s'.gpr r = s.gpr r := by
  refine WP.mono (WP.gprsLink hc hg (fun r hr => ?_) h) fun s' ⟨q, g⟩ => ⟨q, fun r hr => g r ?_⟩
  · revert r; decide
  · by_cases h30 : r = .x30
    · exact .inl h30
    · exact .inr (List.mem_filter.mpr ⟨hr, by simpa using h30⟩)

end VG.AArch64.CallLink
