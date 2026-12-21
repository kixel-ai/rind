module
public import Rind.AssemblyAxiom
public import Rind.Abi
public import Rind.X86_64.SlhDsa.AssemblyExternal
public import Rind.X86_64.KeccakPermuteLayout
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom

namespace rind.x86_64.keccakPermute

def call (a : Std.Array core.core_arch.x86.__m256i 25#usize) (k : Std.Array U64 104#usize) := low.x86_64.sha3_keccak4x_avx2.permute a k

/-- Rust passes the exclusive vectors and the shared constants, which are
apart. A block without `nostack` may use the stack below RSP, which holds
none of either borrow. -/
def binding (aReg kReg : Reg) (a : Std.Array core.core_arch.x86.__m256i 25#usize)
    (k : Std.Array U64 104#usize) (s u : Rind.X86_64.State) (r : Std.Array core.core_arch.x86.__m256i 25#usize) : Binding :=
  let sp := s.vg.gpr .rsp
  let vs : Region := ⟨s.vg.gpr aReg, 800⟩
  let ks : Region := ⟨s.vg.gpr kReg, 832⟩
  { entry := [s.vg.rd = [ks], s.vg.wr = [⟨sp, 0⟩, vs], s.lo.toNat + 832 ≤ sp.toNat,
      (tmp s).Disjoint vs, (tmp s).Disjoint ks, ks.Disjoint vs]
    frame := [∀ g, g ∉ [.rax, .rdx, .rsi, .rdi, .r11] → u.vg.gpr g = s.vg.gpr g,
      other u = other s, u.vg.rd = s.vg.rd, u.vg.wr = s.vg.wr,
      abi.Outside [tmp s, vs] s.vg.mem u.vg.mem]
    reads := [
      ⟨_, vectors s.vg.mem (s.vg.gpr .rdi), vectors s.vg.mem (s.vg.gpr aReg), a.val⟩,
      ⟨_, words s.vg.mem (s.vg.gpr .r8), words s.vg.mem (s.vg.gpr kReg), k.val.map (·.bv)⟩,
      ⟨_, vectors u.vg.mem (s.vg.gpr .rdi), vectors u.vg.mem (s.vg.gpr aReg), r.val⟩]
    premises := []
    pub := [⟨_, s.vg.gpr aReg⟩, ⟨_, s.vg.gpr kReg⟩, ⟨_, sp⟩] }

end rind.x86_64.keccakPermute
