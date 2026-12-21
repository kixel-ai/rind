module
public import Rind.Aarch64.AsmLayout
public import RindIsa.AArch64.MixAdd
@[expose] public section

open VG VG.AArch64 Rind.AArch64.MixAdd rind.aarch64.asm
namespace rind.aarch64.mix

abbrev Pair := Addr × Addr

def get (m : Mem) (a : Addr) : Pair := (m.read a 8, m.read (a + 8) 8)

def shift (a : Addr) (i : Nat) := a + BitVec.ofNat 64 (16 * i)

def size (c : Curve) : Nat := match c with | .p256 => 192 | .p384 => 352

structure Args where
  dst : Addr
  jac : Addr
  aff : Addr
  stack : Addr

def args (c : Curve) (s : S) : Args :=
  ⟨s.vg.gpr .x0, s.vg.gpr .x1, s.vg.gpr .x2, s.vg.sp - BitVec.ofNat 64 (size c)⟩

def Args.base (a : Args) : Space → Addr
  | .jac => a.jac
  | .aff => a.aff
  | .tmp => a.stack
  | .out => a.dst

def count (c : Curve) : Space → Nat
  | .jac | .out => 3 * c.width
  | .aff => 2 * c.width
  | .tmp => 6 * c.width

def region (c : Curve) (a : Args) (k : Space) : Region :=
  ⟨a.base k, if k = .tmp then size c else 16 * count c k⟩

def observe (m : Mem) (a : Addr) (i n : Nat) : List Pair :=
  (List.range n).map fun j => get m (shift a (i+j))

def limbs (m : Mem) (a : Addr) (i n : Nat) : List Addr :=
  (observe m a i n).flatMap fun p => [p.1, p.2]

end rind.aarch64.mix
