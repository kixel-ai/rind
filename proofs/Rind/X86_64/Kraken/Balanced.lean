module
public import Rind.X86_64.Kraken.Stack
import VerifiedGarbage.Proof.Framework.X86_64.Depth

/-!
# Code that never touches the stack pointer gives it back

Most routines keep what they need in registers. A call moves the stack
pointer, but the model lets no callee return unless it is back where the call
left it. So one check of the instructions settles `rsp` for all of these, and
the few that move it themselves say so in their contracts.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- Whether an instruction leaves `rsp` alone. -/
def stays : Instr → Bool
  | .push _ | .pop _ | .aluRsp .. | .leaRsp _ | .movRsp _ => false
  | .vg i | .ps i | .pad _ i => !VG.X86_64.isa.writesSp i
  | .mulxD32 hi lo _ => hi != .rsp && lo != .rsp
  | .neg d | .dec d | .inc d | .cmov _ d _ | .sar d _ | .shrd d .. | .shrd32Self d _ | .pextrq d .. | .imulMem d _
  | .dec32 d | .bzhi d .. | .imul32 d _ | .vmovqR d _ => d != .rsp
  | _ => true

private theorem set_other (g : Cpu) {d : Gpr} (v : BitVec 64) (h : (d != .rsp) = true) :
    (g.setReg d v).gpr .rsp = g.gpr .rsp :=
  ite_eq_right fun e => absurd e.symm (bne_iff_ne.mp h)

private theorem setVy_gpr (g : Cpu) (d : VG.X86_64.VReg) (v : BitVec 256) : (g.setVy d v).gpr = g.gpr := by
  cases d <;> rfl

private theorem setVz_gpr (g : Cpu) (d : VG.X86_64.VReg) (a b c e : BitVec 128) : (g.setVz d a b c e).gpr = g.gpr := by
  cases d <;> rfl

private theorem stored {p : Prop} [Decidable p] {g g' h : Cpu} (e : (if p then some h else none) = some g')
    (same : h.gpr = g.gpr) : g'.gpr .rsp = g.gpr .rsp := by
  split at e <;> cases e; exact congrFun same _

theorem exec_stays {i : Instr} {s t : State} (still : stays i = true) (e : exec i s = some t) :
    t.vg.gpr .rsp = s.vg.gpr .rsp := by
  unfold exec at e
  split at e
  all_goals first
    | cases still
    | skip
  all_goals
    try dsimp only at e
    repeat' first
      | split at e
      | simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at e
  all_goals
    first
    | subst e
    | (obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := e)
    | (obtain ⟨_, step, rfl⟩ := e)
  all_goals first
    | rfl
    | exact VG.X86_64.exec_rsp (by simpa [stays] using still) step
    | exact VG.X86_64.exec_rsp rfl step
    | exact stored step rfl
    | exact set_other _ _ still
    | exact set_other _ _ (bne_iff_ne.mpr ‹_›)
    | exact set_other _ _ (bne_iff_ne.mpr (And.left ‹_›))
    | exact (set_other _ _ (bne_iff_ne.mpr (And.right ‹_›))).trans (set_other _ _ (bne_iff_ne.mpr (And.left ‹_›)))
    | exact congrFun (setVy_gpr _ _ _) _
    | exact congrFun (setVz_gpr _ _ _ _ _ _) _
    | (rename_i op; cases op <;> exact congrFun (setVz_gpr _ _ _ _ _ _) _)
    | (split
       · exact set_other _ _ still
       · rfl)
    | exact (stored step rfl :)

/-- A callee returns only from where its caller's call left the stack pointer. -/
theorem Exec.balanced {code : VG.Prog isa} (still : code.all stays = true) {s t : State} {l}
    (e : VG.Exec isa code s l t) : t.vg.gpr .rsp = s.vg.gpr .rsp :=
  VG.Exec.keep (fun s : State => s.vg.gpr .rsp) (ok := fun i => stays i = true) exec_stays
    (fun _ push => by cases push) (VG.Code.all_instrs still) (.inr fun s u v t enter leave same => by
      simp only [isa, call, Option.bind_eq_some_iff, Option.map_eq_some_iff] at enter
      obtain ⟨w, move, g, store, rfl⟩ := enter
      simp only [isa, ret] at leave
      split at leave <;> try contradiction
      have down : g.gpr .rsp = s.vg.gpr .rsp - 8 := (stored store rfl).trans (moveSp_rsp move)
      rw [moveSp_rsp leave, same.trans down, BitVec.sub_add_cancel]) e

end Rind.X86_64.Ground
