module
import all ArmPilot.Scope
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.Sha256ScalarAsm

/-! # Scalar SHA-256 from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 Sha256Scalar

variable {im : Image} {p : Addr}

/-- K256 is the only relocation pair. The inner CBNZ repeats the schedule
expansion and the outer B.NE returns to the next input block. -/
theorem sha256ScalarLayout (h : LoadedCode im prog p) : FunctionAt im prog p := by
  -- Reduce the emitted function once for the whole certificate.
  have checked :
      blockRange prog prologue 0 16 ∧
      blockRange prog (head ++ (List.range 15).flatMap early ++ late 15) 16 379 ∧
      blockRange prog body 379 875 ∧
      site prog 875 = (branchWord (.vg (.nonzero .w .x19)) (379-875)).map (·, none) ∧
      blockRange prog tail 876 897 ∧
      site prog 897 = (branchWord (.flags .ne) (16-897)).map (·, none) ∧
      blockRange prog epilogue 898 905 ∧ site prog 905 = some (AArch64.retWord, none) := by
    decide +kernel
  obtain ⟨enter, first, expand, innerTest, last, outerTest, leave, ret⟩ := checked
  exact h.finish 905 ret (.seq (h.block enter) (.seq (q := wordPc p 898)
    (.loop (.seq (h.block first) (.seq (q := wordPc p 876)
      (.loop (h.block expand) (h.test _ 875 379 (by decide) innerTest)) (h.block last)))
      (h.test _ 897 16 (by decide) outerTest)) (h.block leave)))

private theorem sha256Scalar_preservesX30 :
    PreservesX30 Sha256Scalar.prog rind.aarch64.sha256Scalar.Pre := by
  intro s t u pre run
  obtain ⟨_, correct, post⟩ := rind.aarch64.sha256Scalar.correct s pre
  rw [(run.det correct).2]
  exact post.abi.1 .x30 (by decide)

theorem sha256Scalar_returned (h : LoadedCode im prog p) :
    Returned im prog p rind.aarch64.sha256Scalar.Pre := by
  obtain ⟨_, layout, ret⟩ := sha256ScalarLayout h
  exact (layout.lifted (by decide +kernel) (by decide +kernel)).returned sha256Scalar_preservesX30 ret

theorem sha256Scalar (h : LoadedCode im prog p) :
    ReturnedConstant im prog p rind.aarch64.sha256Scalar.Pre rind.aarch64.sha256hw.Pub :=
  (sha256Scalar_returned h).constant rind.aarch64.sha256Scalar.constant_time

/-- Each call returns its own hash with the memory and ABI guarantees. Both
executions fetch the same PCs and append the same data addresses. -/
theorem sha256ScalarSail {a b : Machine} {s u : State} (h : LoadedCode im prog a.pc)
    (pc : b.pc = a.pc) (pre : rind.aarch64.sha256Scalar.Pre s)
    (other : rind.aarch64.sha256Scalar.Pre u) (pub : rind.aarch64.sha256hw.Pub s u)
    (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    ∃ pcs data x y v w, SailExec im a pcs x ∧ SailExec im b pcs y ∧
      RindRelated v x ∧ RindRelated w y ∧
      rind.aarch64.sha256Scalar.Post s v ∧ rind.aarch64.sha256Scalar.Post u w ∧
      x.pc = a.x 30 ∧ y.pc = b.x 30 ∧ x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data := by
  obtain ⟨v, run, post⟩ := rind.aarch64.sha256Scalar.correct s pre
  obtain ⟨w, run', post'⟩ := rind.aarch64.sha256Scalar.correct u other
  obtain ⟨pcs, data, x, y, path, path', rv, rw, lr, lr', log, log'⟩ :=
    sha256Scalar h pre other pub run run' rel rel' sym sym' rfl pc
  exact ⟨pcs, data, x, y, v, w, path, path', rv, rw, post, post', lr, lr', log, log'⟩

end ArmPilot.Routine

/-- info: 'ArmPilot.Routine.sha256ScalarLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArmPilot.Routine.sha256ScalarLayout
