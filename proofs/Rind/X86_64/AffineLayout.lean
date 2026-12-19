module
public import Rind.X86_64.MontLayout
public import RindIsa.X86_64.Affine
@[expose] public section

namespace rind.x86_64.affine
open VG VG.X86_64 rind.x86_64.mul4x

abbrev S := Rind.X86_64.State

abbrev W := BitVec 64

structure Words where
  a : W
  b : W
  c : W
  d : W

namespace Words

def val (x : Words) : Nat :=
  x.a.toNat + 2^64 * x.b.toNat + 2^128 * x.c.toNat + 2^192 * x.d.toNat

end Words

def load (m : VG.Mem) (p : Addr) : Words :=
  ⟨m.readW p 64, m.readW (wa p 1) 64, m.readW (wa p 2) 64, m.readW (wa p 3) 64⟩

def triple (m : Mem) (p : Addr) := (load m p, load m (wa p 4), load m (wa p 8))
def pair (m : Mem) (q : Addr) := ((load m q).val, (load m (wa q 4)).val)

def values (p : Words × Words × Words) := (p.1.val, p.2.1.val, p.2.2.val)

end rind.x86_64.affine
