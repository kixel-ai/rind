module
public import RindIsa.AArch64

@[expose] public section
namespace ArmPilot
open VG VG.AArch64

/-- One address per Mem_read or Mem_set, in increasing element order.
Arithmetic on addresses wraps at 64 bits, including inside a group. -/
def elements (base : Addr) (bytes count : Nat) : List Addr :=
  (List.range count).map fun i => base + BitVec.ofNat 64 (bytes * i)

/-- Expand each reported 16-byte block in a multiple-structure transfer.
The instruction fixes the element size independently of the data. -/
def accesses (i : Rind.AArch64.Instr) (xs : List Addr) : List Addr :=
  match i with
  | .ld1 _ a .. | .st1 _ a .. | .ld2Post a .. =>
    xs.flatMap fun base => elements base (a.esize / 8) (128 / a.esize)
  | .st1B8Post .. => xs.flatMap fun base => elements base 1 8
  | _ => xs

private theorem blocks (base : Addr) (a : VArr) (n : Nat) :
    ((List.range n).map fun j => base + BitVec.ofNat 64 (16 * j)).flatMap
      (fun p => elements p (a.esize / 8) (128 / a.esize)) =
    elements base (a.esize / 8) (128 / a.esize * n) := by
  induction n with
  | zero => simp [elements]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, ih, Nat.mul_succ]
    simp only [elements, List.range_add, List.map_append, List.flatMap_cons,
      List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.map_map]
    have width : a.esize / 8 * (128 / a.esize) = 16 := by cases a <;> decide
    simp only [Function.comp_def, Nat.mul_add, ← Nat.mul_assoc, width, BitVec.ofNat_add,
      BitVec.add_assoc]

theorem ld1_trace (s : Rind.AArch64.State) (n : Nat) (a : VArr) (t : VReg) (r : Reg) (post : Bool) :
    let i := Rind.AArch64.Instr.ld1 n a t r post
    accesses i (Rind.AArch64.addrs i s) = elements (s.vg.gpr r) (a.esize / 8) (128 / a.esize * n) :=
  blocks _ a n

theorem st1_trace (s : Rind.AArch64.State) (n : Nat) (a : VArr) (t : VReg) (r : Reg) (post : Bool) :
    let i := Rind.AArch64.Instr.st1 n a t r post
    accesses i (Rind.AArch64.addrs i s) = elements (s.vg.gpr r) (a.esize / 8) (128 / a.esize * n) :=
  blocks _ a n

theorem ld2_trace (s : Rind.AArch64.State) (a : VArr) (t : VReg) (r : Reg) :
    let i := Rind.AArch64.Instr.ld2Post a t r
    accesses i (Rind.AArch64.addrs i s) = elements (s.vg.gpr r) (a.esize / 8) (128 / a.esize * 2) := by
  have h := blocks (s.vg.gpr r) a 2
  rw [show List.range 2 = [0, 1] by decide, List.map_cons, List.map_cons, List.map_nil,
    Nat.mul_zero, Nat.mul_one, BitVec.add_zero] at h
  exact h

end ArmPilot
