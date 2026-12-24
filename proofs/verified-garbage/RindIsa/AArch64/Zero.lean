module
public import RindIsa.AArch64
public import RindIsa.Zero
@[expose] public section

namespace Rind.AArch64.Zero
open VG VG.AArch64 Rind.Zero

def view : View isa where
  ptr s := s.vg.gpr .x0
  len s := s.vg.gpr .x1
  mem s := s.vg.mem
  wr s := s.vg.wr
  saved s := s.vg.gpr .x19
  zero s := s.vg.gpr .x2 = 0 ∧ s.vg.v .v0 = 0

def phase (n : Nat) (store : VG.AArch64.Instr) : Phase isa where
  width := n
  skip := .flags .lo
  again := .flags .hs
  test := .block [.cmpImm .x1 n]
  step := .block [.vg store, .vg (.addImm .x .x0 .x0 n), .vg (.subImm .x .x1 .x1 n)]

def start : Prog isa := .block [.vg (.vop (.movi0 .v0)), .vg (.logic .eor .x .x2 .x2 .x2)]
def wide := phase 16 (.strq .v0 .x0 0)
def word := phase 8 (.str .x .x2 .x0 0)
def byte := phase 1 (.strb .x2 .x0 0)
def prog := program start wide word byte (.block [])

private theorem block {is : List Rind.AArch64.Instr} {s u : Rind.AArch64.State} {tr : List Leak}
    {P : Rind.AArch64.State → Prop} (e : execBlock isa is s = some (u, tr)) (post : P u) :
    ∃ u, Exec isa (.block is) s tr u ∧ P u := ⟨_, .block e, post⟩

private theorem sameTest {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by simp [h]

private theorem oppositeTest {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬q) :
    decide p = !decide q := by simp [h]

-- Prove the carry comparison before specializing the immediate. This keeps
-- the kernels from reducing a comparison with a concrete 64-bit complement.
private theorem test (n : Nat) (hn : n < 4096) (s : Rind.AArch64.State) (hz : view.zero s) :
    ∃ t, Exec isa (.block [.cmpImm .x1 n]) s [] t ∧ Same view s t ∧
      isa.eval (.flags .lo) t = some (decide ((view.len s).toNat < n)) ∧
      isa.eval (.flags .hs) t = some (decide (n ≤ (view.len s).toNat)) := by
  apply block
  · simp [execBlock, isa, Rind.AArch64.exec, Rind.AArch64.addrs, hn] <;> rfl
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, hz⟩, ?_, ?_⟩
  all_goals
    simp only [isa, view, CondCode.holds, VG.AArch64.State.flagsAdd, Option.some.injEq]
    first | (symm; apply oppositeTest) | apply sameTest
    simp [BitVec.toNat_ofNat, Bool.toNat,
      Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem correct : Clears view prog := by
  apply clears (one := rfl)
  · intro s
    unfold start
    apply block
    · rfl
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
      simp [view, VG.AArch64.State.write, VG.AArch64.State.setV]
  case stop => exact fun _ => ⟨_, .block rfl, rfl, rfl⟩
  all_goals refine ⟨by decide, test _ (by decide), ?_⟩
  all_goals
    intro s hz
    simp [view] at hz
    simp only [wide, word, byte, phase, view]
    intro h
    apply block
    case e =>
      simp [execBlock, isa, Rind.AArch64.exec, VG.AArch64.exec, addr, VG.AArch64.State.store,
        Size.bytes, Rind.AArch64.addrs, VG.AArch64.addrs, *]
      rfl
    simp [VG.AArch64.State.write, VG.AArch64.State.read, Size.bits, hz.1, hz.2] <;> rfl

end Rind.AArch64.Zero
