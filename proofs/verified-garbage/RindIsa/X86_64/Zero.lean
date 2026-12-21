module
public import RindIsa.X86_64
public import RindIsa.Zero
@[expose] public section

namespace Rind.X86_64.Zero
open VG VG.X86_64 Rind.Zero

def view (avx : Bool) : View isa where
  ptr s := s.vg.gpr .rdi
  len s := s.vg.gpr .rsi
  mem s := s.vg.mem
  wr s := s.vg.wr
  saved s := s.vg.gpr .rbx
  zero s := s.vg.gpr .rax = 0 ∧ s.vg.xmm .xmm0 = 0 ∧ (avx = true → s.vg.ymmHi .xmm0 = 0)

def phase (n : Nat) (store : VG.X86_64.Instr) : Phase isa :=
  let imm := Src.imm (BitVec.ofNat 32 n)
  { width := n, skip := .vg .b, again := .vg .ae
    test := .block [.vg (.alu .cmp .rsi imm)]
    step := .block [.vg store, .vg (.alu .add .rdi imm), .vg (.alu .sub .rsi imm)] }

def start (avx : Bool) : Prog isa := .block [
  if avx then .vg (.vop (.vbin .vpxor .l256 .xmm0 .xmm0 .xmm0))
  else .vg (.xop (.bin .pxor .xmm0 .xmm0)),
  .vg (.alu32 .xor .rax (.reg .rax))]

def wide (avx : Bool) : Phase isa :=
  if avx then phase 32 (.vmovdquStore .l256 {base := .rdi} .xmm0)
  else phase 16 (.movdquStore {base := .rdi} .xmm0)

def word := phase 8 (.store {base := .rdi} .rax)
def byte := phase 1 (.store8 {base := .rdi} .rax)
def finish (avx : Bool) : Prog isa := .block (if avx then [.vg (.vop .vzeroupper)] else [])

def prog (avx : Bool) := program (start avx) (wide avx) word byte (finish avx)

private theorem block {is : List Rind.X86_64.Instr} {s u : Rind.X86_64.State} {tr : List Leak}
    {P : Rind.X86_64.State → Prop} (e : execBlock isa is s = some (u, tr)) (post : P u) :
    ∃ u, Exec isa (.block is) s tr u ∧ P u := ⟨_, .block e, post⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem correct (avx : Bool) : Clears (view avx) (prog avx) := by
  apply clears (one := rfl)
  · intro s
    cases avx <;> unfold start <;> apply block
    all_goals first | rfl | refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    all_goals simp [view, XOp.exec, VOp.exec, VBinOp.sse, XBinOp.eval,
      VG.X86_64.State.setV, VG.X86_64.State.setXmm, VG.X86_64.State.setReg32,
      VG.X86_64.State.setReg, VG.X86_64.State.setFlags, arithFlags]
  case stop =>
    intro s
    cases avx <;> exact ⟨_, .block rfl, rfl, rfl⟩
  all_goals
    cases avx <;> refine ⟨by decide, ?_, ?_⟩
  all_goals
    intro s hz
    simp [view] at hz
    simp only [wide, word, byte, phase, Bool.false_eq_true, ↓reduceIte, view]
    try intro h
    apply block
    case e =>
      simp [execBlock, isa, Rind.X86_64.exec, VG.X86_64.exec, VG.X86_64.State.ea,
        VG.X86_64.State.store8, VG.X86_64.State.store64, VG.X86_64.State.store128,
        VG.X86_64.State.store256, execAlu, readSrc, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs, *]
      rfl
    first
    | refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    | simp [VG.X86_64.State.setReg, VG.X86_64.State.setFlags, arithFlags, Mem.writeW,
        VG.X86_64.State.ymm, hz.1, hz.2] <;> rfl
  all_goals
    simp [Rind.X86_64.eval, VG.X86_64.eval, arithFlags,
      VG.X86_64.State.setFlags, *] <;> first | omega | (apply Bool.eq_iff_iff.mpr; simp <;> omega)

end Rind.X86_64.Zero
