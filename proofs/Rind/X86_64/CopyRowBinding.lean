module
public import Rind.Abi
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.CopyRowLayout
@[expose] public section

open Aeneas Aeneas.Std VG Rind.X86_64.CopyRow

namespace rind.x86_64.copyRow

/-- RDI and RSI point at the borrowed slices. The private frame lies
immediately below the incoming stack pointer. -/
def args (z : Slice U64) (height : U64) (s : S) : Public :=
  ⟨s.vg.gpr .rdi, s.vg.gpr .rsi, s.vg.gpr .rsp - 16, z.length, height.val⟩

def words (m : Mem) (addr : Addr) (xs : List U64) : Prop :=
  ∀ i (hi : i < xs.length), m.readW (addr + bv (8*i)) 64 = xs[i].bv

def call (z table : Slice U64) (height index : U64) (token : low.x86_64.cpu.HaveAvx2) : abi.Call Rind.X86_64.isa (Slice U64) where
  rust := low.x86_64.bignum_copy_row_from_table_avx2.copy_row z table height index token
  code := prog
  entry s := Entry (args z height s) s ∧ s.vg.gpr .r8 = index.bv ∧ words s.vg.mem (s.vg.gpr .rsi) table.val
  frame s u := saved u = saved s ∧ u.vg.gpr .rsp = s.vg.gpr .rsp ∧
    abi.Outside [(args z height s).stack, (args z height s).dest] s.vg.mem u.vg.mem
  output s u r := r.length = z.length ∧ words u.vg.mem (s.vg.gpr .rdi) r.val

end rind.x86_64.copyRow
