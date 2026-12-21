module
public import Rind.Abi
public import RindIsa.X86_64.AesCbcVaes
public import Rind.X86_64.Aes.AssemblyExternal
public import Rind.BytesLayout
public import Rind.Leakage
@[expose] public section

namespace rind.x86_64
open rind.x86_64.aes

open Aeneas Aeneas.Std Result rind.spec
open Rind.X86_64.AesCbcVaes (sysv prog)

abbrev CbcBlocks := Slice (Std.Array U8 16#usize)

/-- The bytes of each block in the wrapper's uniquely borrowed slice. -/
def cbcBlockBytes (s : CbcBlocks) : List (List VG.Byte) := s.val.map fun b => bvs b.val

/-- The round count `HwDecKey::schedule` passes to assembly. -/
def vaesCbcRounds : low.x86_64.aes.HwDecKey → Nat
  | .Aes128 _ => 10
  | .Aes192 _ => 12
  | .Aes256 _ => 14

/-- The schedule prefix at the address `HwDecKey::schedule` passes. -/
def vaesCbcSchedule : low.x86_64.aes.HwDecKey → List VG.Byte
  | .Aes128 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes
  | .Aes192 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes
  | .Aes256 k => k.round_keys.val.flatMap rind.vale.leQuad32ToBytes

/-- CBC counts blocks, with sixteen consecutive bytes per block. -/
def cbcMemory (m : VG.Mem) (p : VG.Addr) (n : Nat) :=
  (List.range n).map fun i => memoryBytes m (p + BitVec.ofNat 64 (16 * i)) 16

/-- CBC returns the blocks at the original data pointer. The wrapper's
local IV and scratch are unobservable. The routine leaves scratch clean. -/
def vaesCbcCall (k : low.x86_64.aes.HwDecKey) (token : low.x86_64.cpu.HaveVaesForAesCbc)
    (iv : Std.Array U8 16#usize) (blocks : CbcBlocks) : abi.Call Rind.X86_64.isa CbcBlocks where
  rust := low.x86_64.aes_cbc.vaes_decrypt k token iv blocks
  code := prog
  entry := fun s =>
    let g := s.vg.gpr
    (leakage.aesContract sysv 0).pre s ∧ (g .rsi).toNat = vaesCbcRounds k ∧
    memoryBytes s.vg.mem (g .rdi) (16 * ((g .rsi).toNat + 1)) = vaesCbcSchedule k ∧
    memoryBytes s.vg.mem (g .rdx) 16 = bvs iv.val ∧
    cbcMemory s.vg.mem (g .rcx) (g .r8).toNat = cbcBlockBytes blocks
  frame := fun s u => VG.X86_64.abiPreserved s.vg u.vg ∧
    abi.Outside s.vg.wr s.vg.mem u.vg.mem ∧
    ∀ a, VG.Region.Contains ⟨s.vg.gpr .r9, 2176⟩ a 1 →
      u.vg.mem a = s.vg.mem a ∨ u.vg.mem a = 0
  output := fun s u r => cbcBlockBytes r = cbcMemory u.vg.mem (s.vg.gpr .rcx) (s.vg.gpr .r8).toNat

end rind.x86_64
