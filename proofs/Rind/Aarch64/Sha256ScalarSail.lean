module
import all ArmPilot.Scope
public import Rind.Aarch64.SailCall
public import Rind.Aarch64.Sha256ScalarAsm

/-! # Scalar SHA-256 from the linked entry through RET -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64 Sha256Scalar

variable {im : Image} {p : Addr}

/-- Each call returns its own hash with the memory and ABI guarantees. Both
machines' own word-by-word runs fetch the same PCs and append the same data
addresses. A call-free function needs no call resolution. -/
theorem sha256ScalarSail {a b : Machine} {s u : State} (h : LoadedCode im prog a.pc)
    (pc : b.pc = a.pc) (pre : rind.aarch64.sha256Scalar.Pre s)
    (other : rind.aarch64.sha256Scalar.Pre u) (pub : rind.aarch64.sha256hw.Pub s u)
    (rel : RindRelated s a) (rel' : RindRelated u b)
    (sym : s.vg.syms = im.symbols) (sym' : u.vg.syms = im.symbols) :
    Paired im.Runs a b (rind.aarch64.sha256Scalar.Post s) (rind.aarch64.sha256Scalar.Post u) := by
  obtain ⟨v, run, post⟩ := rind.aarch64.sha256Scalar.correct s pre
  obtain ⟨w, run', post'⟩ := rind.aarch64.sha256Scalar.correct u other
  rw [← rind.aarch64.sha256Scalar.constant_time _ _ _ _ _ _ pre other pub run run'] at run'
  exact h.paired (by decide +kernel) (by decide +kernel) (by decide +kernel) run run'
    (post.abi.1 .x30 (by decide)) (post'.abi.1 .x30 (by decide)) pc rel rel' sym sym' post post'

end ArmPilot.Routine
