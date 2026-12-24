module
public import Rind.Aarch64.VgCall
@[expose] public section

/-! What RindIsa's states say a routine keeps, on the machine itself. -/

open VG VG.AArch64 Rind.AArch64
namespace ArmPilot.Routine

/-- A routine that keeps the callee-saved registers of the state that describes
a machine keeps the machine's. RindIsa's state has no x18, so the machine's run
says that much. -/
theorem Preserves.of_abi {s : Running} {rd wr : List Region} {u : Rind.AArch64.State} {z : Machine} {w : Addr → Bool}
    (rel : RindRelated u z) (abi : abiPreserved (describe s rd wr) u.vg) (fp : u.x29 = s.cpu.x 29)
    (x18 : z.x 18 = s.cpu.x 18) (dit : u.vg.dit = s.cpu.dit) (mem : ∀ x, w x = false → u.vg.mem x = s.cpu.mem x) :
    Preserves w s.cpu z where
  mem x hx := (congrFun rel.mem x).trans (mem x hx)
  sp := rel.sp.trans abi.2.1
  gpr i lo hi := by
    have : ∀ i < 31, 18 ≤ i → i = 18 ∨ i = 29 ∨ ∃ r ∈ preserved, r.index = i := by decide
    obtain rfl | rfl | ⟨r, hr, rfl⟩ := this i (by omega) lo
    · exact x18
    · exact rel.fp.trans fp
    · exact (rel.gpr r).trans (abi.1 r hr)
  vector i lo hi := by
    have : ∀ i < 16, 8 ≤ i → ∃ r ∈ preservedV, r.index = i := by decide
    obtain ⟨r, hr, rfl⟩ := this i hi lo
    have low {n : Nat} (x : BitVec n) : x.setWidth 64 = (x.setWidth 128).extractLsb' 0 64 := by
      ext i hi
      simp [show i < 128 by omega]
    rw [low, low, rel.low r]
    exact abi.2.2 r hr
  dit := rel.dit.trans dit

end ArmPilot.Routine
