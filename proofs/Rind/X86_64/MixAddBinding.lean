module
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.MixAddLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom
namespace rind.x86_64.mixAdd

def p256Call (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :=
  low.x86_64.p256_montjmixadd.p256_montjmixadd p3 p1 p2

def p256_altCall (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :=
  low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt p3 p1 p2

def p384Call (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :=
  low.x86_64.p384_montjmixadd.p384_montjmixadd p3 p1 p2

def p384_altCall (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :=
  low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt p3 p1 p2

def words (mem : Mem) (a : Addr) (off n : Nat) :=
  (List.range n).map fun i => mem.readW (a + BitVec.ofNat 64 (8 * (off+i))) 64

/-- Rust supplies the three buffers, disjoint from the block's private stack.
Only the affine x and the output z enter the relational specification. -/
def binding (w : Bool) (n m : Usize) (dst jac aff : Reg) (writes : List Reg)
    (_p3 p1 : Std.Array U64 n) (p2 : Std.Array U64 m) (s u : S) (r : Std.Array U64 n) : Binding :=
  let sp := s.vg.gpr .rsp
  let a := s.vg.gpr dst
  let b := s.vg.gpr jac
  let c := s.vg.gpr aff
  let out : Region := ⟨a, 8*n.val⟩
  let x : Region := ⟨b, 8*n.val⟩
  let y : Region := ⟨c, 8*m.val⟩
  let tmp : Region := ⟨sp - BitVec.ofNat 64 (size w), size w⟩
  { entry := [s.vg.rd = [x, y], s.vg.wr = [⟨sp, 0⟩, out], s.lo.toNat + size w ≤ sp.toNat,
      tmp.Disjoint x, tmp.Disjoint y, tmp.Disjoint out]
    frame := [∀ i ∉ writes, u.vg.gpr i = s.vg.gpr i,
      ∀ i ∈ saves, u.vg.gpr i = s.vg.gpr i, u.vg.rd = s.vg.rd, u.vg.wr = s.vg.wr,
      preserved u = preserved s, abi.Outside [tmp, out] s.vg.mem u.vg.mem]
    reads := [
      ⟨List Addr, observe s s (left w), words s.vg.mem b 0 n.val, p1.val.map (·.bv)⟩,
      ⟨List Addr, observe s s (right w), words s.vg.mem c 0 (m.val/2), (p2.val.take (m.val/2)).map (·.bv)⟩,
      ⟨List Addr, observe s u (result w), words u.vg.mem a m.val (m.val/2),
        ((r.val.drop m.val).take (m.val/2)).map (·.bv)⟩]
    premises := []
    pub := [⟨_, a⟩, ⟨_, b⟩, ⟨_, c⟩, ⟨_, sp⟩] }

end rind.x86_64.mixAdd
