module
public import VerifiedGarbage.TCB.X86_64.Target
public import Rind.Abi
public import Rind.AssemblyAxiom
public import Rind.Spec
public import Rind.X86_64.Rsa.AssemblyExternal
public import Rind.X86_64.Power5Layout
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64
open rind.spec rind.mont rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.powerx5

namespace rind.x86_64
open rind.x86_64.rsa

/-- One word from each of the interleaved rows of 32 powers. -/
def column (table : List low.x86_64.mont_exp.Row) (p : Nat) : List U64 :=
  table.map fun row => row.val.getD p 0#u64

namespace powerBinding

def power5Call (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row) (m : Slice U64) (n0 i : U64) :=
  low.x86_64.mont_exp.power5_call z table m n0 i

def powerx5Call (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row) (m : Slice U64) (n0 i : U64)
    (t : low.x86_64.cpu.HaveBmi1Bmi2Adx) :=
  low.x86_64.mont_exp.powerx5_call z table m n0 i t

/-- The first six integer arguments use registers. The seventh follows the return address. -/
structure Operands where
  dst : Reg
  src : Reg
  table : Reg
  modulus : Reg
  inverse : Reg
  count : Reg
  indexOffset : Nat

/-- Keep the observation in the same form as the machine theorem. Reducing the
modulus during register substitution expands it into a recursive definition. -/
@[irreducible] def publicWidth (s : S) := width s

/-- The Rust leaves pass the same pointer twice for the in-place square and multiply.
The table pointer advances by one extra row in the assembly but that row is never read. -/
def binding (args : Operands) (strict : Bool) (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice U64) (n0 i : U64) (s u : S) (r : Slice U64) : Binding :=
  let g := s.vg.gpr
  let sp := g .rsp
  let rp := g args.dst
  let ap := g args.src
  let tp := g args.table
  let np := g args.modulus
  let n0p := g args.inverse
  let ip := incAddr s
  let k := width s
  let n := 8 * k
  let M := s.vg.mem
  let value (mem : Mem) (p : Addr) := val (words mem p) k
  let read (p : Addr) (len : Nat) := (⟨p, len⟩ : Region) ∈ s.vg.rd
  let sep (p : Addr) (len : Nat) := rp.toNat + n ≤ p.toNat ∨ p.toNat + len ≤ rp.toNat
  let off (p : Addr) (len : Nat) := OffFrame p len sp k
  { entry := [∃ rest, s.vg.wr = ⟨sp, 8⟩ :: rest ∧ ⟨rp, n⟩ ∈ rest,
      (⟨ap, n⟩ : Region) ∈ s.vg.rd ++ s.vg.wr, read np n, read tp (256 * k), read n0p 8,
      read (sp + BitVec.ofNat 64 args.indexOffset) 8, read ip 32, s.lo.toNat + frameLen k ≤ sp.toNat,
      sp.toNat + 16 ≤ 2 ^ 63, off ap n, off np n, off n0p 8, off rp n, off tp (256 * k + 256), off ip 32,
      sep np n, sep tp (256 * k), sep ip 32, tp.toNat % 16 = 0, ip.toNat % 16 = 0,
      ∀ j < 4, M.readW (wa ip j) 64 = Rind.X86_64.Mulx4xInternal.incWords.getD j 0]
      ++ (if strict then [np.toNat + n < 2 ^ 64] else [])
    frame := [∀ y, n ≤ (y - rp).toNat → frameLen k ≤ (y - (sp - BitVec.ofNat 64 (frameLen k))).toNat →
        u.vg.mem y = M y,
      abiPreserved s.vg u.vg, u.vg.gpr .rax = 1, u.vg.wr = s.vg.wr, u.vg.rd = s.vg.rd]
    reads := [⟨Nat, width s, (g args.count).toNat % 2 ^ 32, m.length⟩,
      ⟨Nat, power s, (M.readW (sp + BitVec.ofNat 64 args.indexOffset) 32).toNat, i.val % 32⟩,
      ⟨Nat, (words M np 0).toNat, (M.readW (wa np 0) 64).toNat, wordsNat m.val % 2 ^ 64⟩,
      ⟨Nat, (M.readW n0p 64).toNat, (M.readW n0p 64).toNat, n0.val⟩,
      ⟨Nat, value M ap, val (fun j => M.readW (wa ap j) 64) k, wordsNat z.val⟩,
      ⟨Nat, value M np, val (fun j => M.readW (wa np j) 64) k, wordsNat m.val⟩,
      ⟨Nat, val (entry M tp (power s)) k, val (fun j => M.readW (wa tp (32 * j + power s)) 64) k,
        wordsNat (column table.val (i.val % 32))⟩,
      ⟨Nat, value u.vg.mem rp, val (fun j => u.vg.mem.readW (wa rp j) 64) k, wordsNat r.val⟩]
    premises := [z.length = m.length, table.length = m.length]
    pub := [⟨_, rp⟩, ⟨_, ap⟩, ⟨_, tp⟩, ⟨_, np⟩, ⟨_, n0p⟩, ⟨_, publicWidth s⟩, ⟨_, sp⟩, ⟨_, ip⟩] }

def power5Binding (args : Operands) (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice U64) (n0 i : U64) (s u : S) (r : Slice U64) : Binding :=
  binding args true z table m n0 i s u r

def powerx5Binding (args : Operands) (z : Slice U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice U64) (n0 i : U64) (_t : low.x86_64.cpu.HaveBmi1Bmi2Adx) (s u : S) (r : Slice U64) : Binding :=
  binding args false z table m n0 i s u r

end powerBinding
end rind.x86_64
