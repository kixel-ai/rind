module
public import Rind.X86_64.MixAddLayout
public import Rind.X86_64.MixAddStep
@[expose] public section

/-! Run the two copies with arbitrary, possibly different addresses. Only
the Jacobian input and the first half of the affine input must agree. -/

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd taint

def before (w : Bool) : Known :=
  ⟨⟨if w then [.rsp, .rdi, .rsi] else [.rsp, .rdi, .rsi, .rbp], false, false⟩,
    entry [], left w ++ right w⟩

def after (w : Bool) (k : Known) :=
  (result w).all (k.words.contains ·) &&
    (if w then [Reg.rsp, .rdi] else [.rsp, .rdi, .rsi]).all (k.ptr.regs.contains ·)

def ok (w : Bool) (f : Field) :=
  match (body f w ++ finish w).foldlM (next w) (before w) with
  | some k => after w k
  | none => false

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem checked256 : ok false p256 := by decide +kernel
theorem checked256Alt : ok false p256Alt := by decide +kernel
theorem checked384 : ok true p384 := by decide +kernel
theorem checked384Alt : ok true p384Alt := by decide +kernel

end rind.x86_64.mixAdd
