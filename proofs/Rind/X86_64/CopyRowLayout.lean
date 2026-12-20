module
public import RindIsa.X86_64.CopyRow
@[expose] public section

/-! The row-copy ABI and execution proof share these entry conditions.
Keep the binding independent of the execution proof. -/
namespace Rind.X86_64.CopyRow
open VG VG.X86_64

abbrev S := Rind.X86_64.State
abbrev bv := BitVec.ofNat 64

/-- The five public inputs. sp is the bottom of the 16-byte stack frame. -/
structure Public where
  z : Addr
  table : Addr
  sp : Addr
  w : Nat
  h : Nat

namespace Public
def dest (p : Public) : Region := ⟨p.z, 8 * p.w⟩
def src (p : Public) : Region := ⟨p.table, p.h * (8 * p.w)⟩
def stack (p : Public) : Region := ⟨p.sp, 16⟩
def dst (p : Public) (c : Nat) := p.z + bv c
def ptr (p : Public) (r c : Nat) := p.table + bv (r * (8 * p.w) + c)
end Public

def saved (s : S) :=
  (s.vg.gpr .rbx, s.vg.gpr .rbp, s.vg.gpr .r12, s.vg.gpr .r13, s.vg.gpr .r14, s.vg.gpr .r15)

def idx (o : S) := (o.vg.gpr .r8).toNat

structure Bounds (p : Public) : Prop where
  width : 8 * p.w < 2^64
  height : p.h < 2^64
  bytes : p.h * (8 * p.w) < 2^64
  space : p.sp.toNat + 16 < 2^64
  disj : p.stack.Disjoint p.dest
  sep : ∀ r ∈ [p.stack, p.dest], p.src.Disjoint r

structure Entry (p : Public) (o : S) : Prop extends Bounds p where
  lo : o.lo.toNat ≤ p.sp.toNat
  sp : o.vg.gpr .rsp = p.sp + 16#64
  z : o.vg.gpr .rdi = p.z
  table : o.vg.gpr .rsi = p.table
  h : o.vg.gpr .rdx = bv p.h
  w : o.vg.gpr .rcx = bv p.w
  rd : o.vg.rd = [p.src]
  wr : o.vg.wr = [⟨p.sp + 16#64, 0⟩, p.dest]

end Rind.X86_64.CopyRow
