module
public import Rind.AssemblyAxiom
public import Rind.X86_64.FunsExternal
public import Rind.X86_64.Generated.S2nBignum
public import Rind.X86_64.Sha256ShaextAsm
@[expose] public section

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG VG.X86_64

namespace rind.x86_64.sha256shaext

/-!
The inline wrapper passes the mutable state, readable slice, count and aligned
static as fixed-register operands. The assembly byte check covers the block and
the static separately. Rust's mutable borrow reserves the 32-byte output.
-/

def wrapperCall (state : Std.Array U32 8#usize) (blocks : Slice U8)
    (token : low.x86_64.cpu.HaveSha256) :=
  low.x86_64.sha256.sha256_compress_blocks_shaext state blocks token

def binding (stateReg inputReg countReg tableReg : Reg) (blockBytes : Nat)
    (state : Std.Array U32 8#usize) (blocks : Slice U8) (_token : low.x86_64.cpu.HaveSha256)
    (s t : S) (r : Std.Array U32 8#usize) : Binding :=
  let stateAt (u : S) := stateWords (u.vg.mem.readW (u.vg.gpr stateReg + 0#64) 128)
    (u.vg.mem.readW (u.vg.gpr stateReg + 16#64) 128)
  let n := (s.vg.gpr countReg).toNat
  let dataAddr (i j : Nat) := s.vg.gpr inputReg + BitVec.ofNat 64 (blockBytes * i + 16 * j)
  let tableAddr := s.vg.gpr tableReg
  { entry := [
      InRegions s.vg.wr (s.vg.gpr stateReg + 0#64) 16,
      InRegions s.vg.wr (s.vg.gpr stateReg + 16#64) 16,
      ∀ i < n, ∀ j < 4, InRegions (s.vg.rd ++ s.vg.wr) (dataAddr i j) 16,
      ∀ d : Int, 0 ≤ d → d < 256 → d % 16 = 0 →
        let a := tableAddr + BitVec.ofInt 64 d
        a.toNat % 16 = 0 ∧
          s.vg.load128 a = some (quad (fun j => rind.spec.s2n.constants[j]!) (d.toNat / 16)),
      (tableAddr + 256#64).toNat % 16 = 0,
      s.vg.load128 (tableAddr + 256#64) = some Rind.X86_64.Sha256Shaext.swapMask]
    frame := [
      ∀ reg, reg ≠ inputReg → reg ≠ countReg → t.vg.gpr reg = s.vg.gpr reg,
      ∀ reg ∉ clobbers, t.vg.xmm reg = s.vg.xmm reg,
      kept t = kept s,
      ∀ a, ¬ (Region.mk (s.vg.gpr stateReg) 32).Contains a 1 → t.vg.mem a = s.vg.mem a]
    reads := [
      ⟨Nat, count s, n, blocks.length / blockBytes⟩,
      ⟨List (BitVec 32), inputHash s, stateAt s, state.val.map (·.bv)⟩,
      ⟨List (BitVec 32), inputHash t, stateAt t, r.val.map (·.bv)⟩,
      ⟨Nat → List (BitVec 32), inputBlocks s,
        fun i => message (fun j => s.vg.mem.readW (dataAddr i j) 128),
        fun i => rind.spec.words (((blocks.val.map (·.bv)).drop (blockBytes * i)).take blockBytes)⟩]
    premises := [blocks.length % blockBytes = 0, blocks.length / blockBytes < 2 ^ 64]
    pub := [⟨_, s.vg.gpr stateReg⟩, ⟨_, s.vg.gpr inputReg⟩,
      ⟨_, s.vg.gpr countReg⟩, ⟨_, tableAddr⟩] }

end rind.x86_64.sha256shaext
