module
public import Rind.AssemblyAxiom
public import Rind.X86_64.SlhDsa.AssemblyExternal
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom

namespace rind.x86_64.keccakStore

abbrev Digests := Std.Array (Std.Array U8 32#usize) 4#usize
abbrev Words := Std.Array core.core_arch.x86.__m256i 4#usize

def call (out : Digests) (v : Words) :=
  low.x86_64.sha3_keccak4x_avx2.transpose_and_store out v

/-- Read one digest without assuming alignment. -/
def bytes (m : Mem) (a : Addr) : Std.Array U8 32#usize :=
  Array.make 32#usize ((List.range 32).map fun i => ⟨m (a + BitVec.ofNat 64 i)⟩) (by simp)

def outputs (m : Mem) (a : Addr) :=
  [bytes m a, bytes m (a + 32), bytes m (a + 64), bytes m (a + 96)]

/-- The first eight vector registers are the only declared clobbers. -/
def frame (s u : Rind.X86_64.State) : Prop :=
  u = { s with vg := { s.vg with xmm := u.vg.xmm, ymmHi := u.vg.ymmHi, zmmHi := u.vg.zmmHi, mem := u.vg.mem } }

/-- The wrapper checker fixes the four YMM inputs and all eight clobbers. -/
def binding (dst : Reg) (_out : Digests) (v : Words) (s u : Rind.X86_64.State) (r : Digests) : Binding :=
  let a := s.vg.gpr dst
  { entry := [s.vg.wr = [⟨a, 128⟩]]
    frame := [frame s u, ∀ i : XReg, 8 ≤ i.ctorIdx → u.vg.zmm i = s.vg.zmm i,
      abi.Outside [⟨a, 128⟩] s.vg.mem u.vg.mem]
    reads := [⟨_, keccak4x.regs s.vg, keccak4x.regs s.vg, v.val⟩,
      ⟨_, outputs u.vg.mem (s.vg.gpr .rdi), outputs u.vg.mem a, r.val⟩]
    premises := []
    pub := [⟨_, a⟩] }

end rind.x86_64.keccakStore
