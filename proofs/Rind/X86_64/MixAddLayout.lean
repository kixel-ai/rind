module
public import RindIsa.X86_64.MixAdd
@[expose] public section

namespace rind.x86_64.mixAdd
open VG VG.X86_64 Rind.X86_64.MixAdd

abbrev S := Rind.X86_64.State

def scratchSize (wide : Bool) : Nat := if wide then 304 else 192

def base (s : S) (r : Reg) : Addr :=
  if r = .rbp ∨ r = .rcx then s.vg.gpr .rdx else s.vg.gpr r

def addr (s : S) (p : MemOp) := base s p.base + BitVec.ofNat 64 p.disp.toNat
def get (s u : S) (p : MemOp) := u.vg.mem.readW (addr s p) 64

def limbs (w : Bool) := if w then 6 else 4
def cells (r : Reg) (off n : Nat) : List MemOp :=
  (List.range n).map fun i => m r (8 * ((off + i : Nat) : Int))

def left (w : Bool) := cells .rsi 0 (3 * limbs w)
def right (w : Bool) := cells (if w then .rcx else .rbp) 0 (limbs w)
def result (w : Bool) := cells .rdi (2 * limbs w) (limbs w)

def observe (s u : S) (ps : List MemOp) := ps.map (get s u)

def size (w : Bool) := scratchSize w + 48

def preserved (s : S) :=
  (s.vg.xmm, s.vg.ymmHi, s.vg.zmmHi, s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.syms, s.lo, s.k)

def saves : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

end rind.x86_64.mixAdd
