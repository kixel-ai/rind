module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.X86_64.SlhDsa.AssemblyExternal
public import Rind.X86_64.Sha256x8Layout
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom

namespace rind.x86_64.sha256x8

def call (c : Std.Array (Std.Array U32 8#usize) 8#usize) (b : Std.Array (Std.Array U8 64#usize) 8#usize)
    (k : Std.Array U32 520#usize) :=
  low.x86_64.sha256x8.compress c b k

/-- Rust passes the exclusive chaining values and the shared blocks and
`TABLE`, which none of them overlaps. A block without `nostack` may use the
stack below RSP, which holds none of the borrows. -/
def binding (dReg bReg kReg : Reg) (c : Std.Array (Std.Array U32 8#usize) 8#usize)
    (b : Std.Array (Std.Array U8 64#usize) 8#usize) (k : Std.Array U32 520#usize)
    (s u : Rind.X86_64.State) (r : Std.Array (Std.Array U32 8#usize) 8#usize) : Binding :=
  let sp := s.vg.gpr .rsp
  let ds : Region := ⟨s.vg.gpr dReg, 256⟩
  let bs : Region := ⟨s.vg.gpr bReg, 512⟩
  let ks : Region := ⟨s.vg.gpr kReg, 2080⟩
  { entry := [s.vg.rd = [bs, ks], s.vg.wr = [⟨sp, 0⟩, ds], s.lo.toNat + 2336 ≤ sp.toNat,
      (tmp s).Disjoint ds, (tmp s).Disjoint bs, (tmp s).Disjoint ks, bs.Disjoint ds, ks.Disjoint ds]
    frame := [∀ g, g ∉ [.rax, .rcx, .r9, .r11] → u.vg.gpr g = s.vg.gpr g,
      other u = other s, u.vg.rd = s.vg.rd, u.vg.wr = s.vg.wr,
      abi.Outside [tmp s, ds] s.vg.mem u.vg.mem]
    reads := [
      ⟨_, states s.vg.mem (s.vg.gpr .rdi), states s.vg.mem (s.vg.gpr dReg),
        c.val.map fun row => row.val.map (·.bv)⟩,
      ⟨_, blocksAt s.vg.mem (s.vg.gpr .rsi), blocksAt s.vg.mem (s.vg.gpr bReg),
        b.val.map fun row => row.val.map (·.bv)⟩,
      ⟨_, tableAt s.vg.mem (s.vg.gpr .rdx), tableAt s.vg.mem (s.vg.gpr kReg), k.val.map (·.bv)⟩,
      ⟨_, states u.vg.mem (s.vg.gpr .rdi), states u.vg.mem (s.vg.gpr dReg),
        r.val.map fun row => row.val.map (·.bv)⟩]
    premises := []
    pub := [⟨_, s.vg.gpr dReg⟩, ⟨_, s.vg.gpr bReg⟩, ⟨_, s.vg.gpr kReg⟩, ⟨_, sp⟩] }

end rind.x86_64.sha256x8
