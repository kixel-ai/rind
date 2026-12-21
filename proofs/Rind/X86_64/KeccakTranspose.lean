module
public import RindIsa.X86_64.KeccakTranspose
public import Rind.Asm
@[expose] public section

/-! Each YMM register holds one word from each of four SHAKE256 states.
This module proves the register-only prefix of `transpose_and_store`.
`KeccakStore` proves the complete block, including its four memory writes. -/

namespace rind.x86_64.keccak4x

open VG VG.X86_64 Rind.X86_64.KeccakTranspose

/-- Run the register shuffle that precedes the digest stores. -/
def run (s : VG.X86_64.State) : VG.X86_64.State :=
  ops.foldl (fun g op => op.exec g) s

theorem run_exec (s : Rind.X86_64.State) :
    Exec Rind.X86_64.isa prog s [] { s with vg := run s.vg } :=
  .block rfl

/-- No public inputs are needed to determine the trace. -/
theorem transpose_ct :
    ConstantTime Rind.X86_64.isa (fun _ => True) (fun _ _ => True) prog := by
  intro s₁ s₂ _ _ _ _ _ _ _ e₁ e₂
  exact (rind.asm.exec_det e₁ (run_exec s₁)).1.trans (rind.asm.exec_det e₂ (run_exec s₂)).1.symm

/-- Mask the sixteen low vector registers to compare the rest of the state. -/
def withoutVectors (s : VG.X86_64.State) : VG.X86_64.State :=
  { s with xmm := fun _ => 0, ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

private theorem erase_set (s : VG.X86_64.State) (r : XReg) (x y : BitVec 128) :
    withoutVectors (s.setV .l256 r x y) = withoutVectors s := rfl

private theorem other_set (s : VG.X86_64.State) (r d : XReg) (x y : BitVec 128)
    (hr : 8 ≤ r.ctorIdx) (hd : d.ctorIdx < 8) : (s.setV .l256 d x y).zmm r = s.zmm r := by
  have h : r ≠ d := fun e => Nat.not_lt_of_ge hr (e.symm ▸ hd)
  simp [State.setV, State.zmm, State.ymm, h]

/-- Only the declared outputs and scratch registers can change. -/
theorem run_frame (s : VG.X86_64.State) :
    withoutVectors (run s) = withoutVectors s ∧
    ∀ r : XReg, 8 ≤ r.ctorIdx → (run s).zmm r = s.zmm r := by
  constructor
  · simp only [run, ops, List.foldl_cons, List.foldl_nil, VOp.exec, erase_set]
  · intro r hr
    simp (disch := first | exact hr | decide) only
      [run, ops, List.foldl_cons, List.foldl_nil, VOp.exec, other_set]

/-- The four inout operands in Rust's order. -/
def regs (s : VG.X86_64.State) : List (BitVec 256) :=
  [s.ymm .xmm0, s.ymm .xmm1, s.ymm .xmm2, s.ymm .xmm3]

/-- The result depends only on the four input registers. -/
theorem run_regs (s : VG.X86_64.State) :
    regs (run s) = [0, 1, 2, 3].map fun j =>
      qword (s.lane .xmm3 (j / 2)) (j % 2) ++ qword (s.lane .xmm2 (j / 2)) (j % 2) ++
      (qword (s.lane .xmm1 (j / 2)) (j % 2) ++ qword (s.lane .xmm0 (j / 2)) (j % 2)) := by
  rfl

/-- Initialize the four input registers. The block reads no other state. -/
def input (v : List (BitVec 256)) : VG.X86_64.State where
  gpr := fun _ => 0
  cf := none
  of := none
  zf := none
  sf := none
  mem := fun _ => 0
  rd := []
  wr := []
  xmm := fun r => (v[r.ctorIdx]?.getD 0).extractLsb' 0 128
  ymmHi := fun r => (v[r.ctorIdx]?.getD 0).extractLsb' 128 128

private theorem half_word (x : BitVec 256) (i j : Nat) (h : j + 64 ≤ 128) :
    (x.extractLsb' i 128).extractLsb' j 64 = x.extractLsb' (i + j) 64 := by
  ext k hk
  simp [show j + k < 128 by omega, Nat.add_assoc]

/-- Word `j` in each input becomes digest `j`, low words first. -/
theorem columns (a b c d : BitVec 256) :
    regs (run (input [a, b, c, d])) = [0, 1, 2, 3].map fun j =>
      d.extractLsb' (64*j) 64 ++ c.extractLsb' (64*j) 64 ++
        b.extractLsb' (64*j) 64 ++ a.extractLsb' (64*j) 64 := by
  rw [run_regs]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp +decide (disch := decide) only [qword, State.lane, input, XReg.ctorIdx,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Nat.reduceMod,
      Nat.reduceMul, ↓reduceIte, half_word, Nat.reduceAdd] <;>
    exact (BitVec.append_assoc (w₁ := 128) (w₂ := 64) (w₃ := 64)).symm

end rind.x86_64.keccak4x
