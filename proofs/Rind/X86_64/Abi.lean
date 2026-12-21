module
public import Rind.BytesLayout
public import Rind.X86_64.CopyRowBinding
public import Rind.X86_64.Generated.VgLinked
public import Rind.X86_64.Generated.AssemblyLinked
public import Rind.X86_64.VpaesBinding
public import Rind.X86_64.GhashSsse3Binding
public import Rind.X86_64.AesCbcVaesBinding
public import Rind.X86_64.Argon2Avx2Binding
public import Rind.X86_64.Argon2Avx512Binding
public import Rind.X86_64.Argon2Ssse3Binding
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.x86_64
open rind.x86_64.asm

section ManualLinked

/- All remaining manual wrappers call extern functions. The inline asm!
blocks use the generated operand and clobber maps in AssemblyLinked. -/

open vpaes Rind.X86_64.Vpaes
open rind.x86_64.low.x86_64.vpaes_x86_64
open rind.x86_64.aes.low.x86_64.vpaes_x86_64

/-- Extern calling conventions awaiting operand extraction. -/
inductive ManualLinked : {α : Type} → abi.Call I α → Prop where
  | argon2 (x y out) : ManualLinked (argon2avx2asm.invocation x y out)
  | argon2Ssse3 (x y out) : ManualLinked (argon2ssse3asm.invocation x y out)
  | argon2Avx512 (x y out) : ManualLinked (argon2avx512asm.invocation x y out)
  | copyRow (z table : Slice U64) (height index : U64) (token : low.x86_64.cpu.HaveAvx2)
      (avx : low.x86_64.cpu.HaveAvx2.check = Result.ok (some token))
      (size : table.length = height.val * z.length) (out : 8 * z.length < 2^64)
      (input : 8 * table.length < 2^64) : ManualLinked (copyRow.call z table height index token)
  | set_encrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      ManualLinked (keyCall (set_encrypt_key key (bits a)) forward setEncryptKey a key)
  | set_decrypt (a : vale.Algorithm) (key : Slice U8) (hk : key.length = 4 * vale.nk a) :
      ManualLinked (keyCall (set_decrypt_key key (bits a)) inverse setDecryptKey a key)
  | encrypt {a kw k} (h : KeyIs a kw k) (b) :
      ManualLinked (blockCall (VpaesKey.encrypt_block k b) encrypt a kw false b)
  | decrypt {a kw k} (h : DecKeyIs a kw k) (b) :
      ManualLinked (blockCall (VpaesDecKey.decrypt_block k b) decrypt a kw true b)
  | ctr {a kw k} (h : KeyIs a kw k) (iv) (blocks : Slice Block) (hn : 16 * blocks.length < 2 ^ 63) :
      ManualLinked (modeCall (VpaesKey.ctr32 k iv blocks) ctr32EncryptBlocks a kw iv blocks none)
  | cbc {a kw key dec} (h : CbcSchedule a kw key dec) (iv) (blocks : Slice Block)
      (hn : 16 * blocks.length < 2 ^ 63) :
      ManualLinked (modeCall (cbc_call blocks (16 * blocks.length) key iv (if dec then 0 else 1))
        Rind.X86_64.Vpaes.cbcEncrypt a kw iv blocks (some dec))
  | ghash (xi t) (bs : Slice (Std.Array U8 16#usize)) (len : BitVec 64)
      (hne : 0 < bs.length) (hlen : len.toNat = 16 * bs.length) (hobj : len.toNat < 2 ^ 63) :
      ManualLinked (ssse3.invocation xi t bs len)
  | vaesCbc (k token iv) (blocks : CbcBlocks) (hn : 16 * blocks.length ≤ Usize.max / 2) :
      ManualLinked (vaesCbcCall k token iv blocks)


end ManualLinked

/-- The two generators and the remaining extern calls exhaust the allowed
programs, execution relations and layouts. -/
inductive Linked : {isa : ISA} → {α Code : Type} → {run : Code → isa.State → List Leak → isa.State → Prop} →
    abi.Invocation isa α Code run → Prop where
  | assembly {isa α Code run} {c : abi.Invocation isa α Code run} : AssemblyLinked c → Linked c
  | vg {α} {c : abi.Call VG.X86_64.isa α} : VgLinked c → Linked c
  | manual {α} {c : abi.Call I α} : ManualLinked c → Linked c

/-- Rust enters the linked x86_64 code with its declared arguments,
permissions and stack space, and observes its specified output locations. -/
axiom sysv_x86_64_call {isa : ISA} {α Code : Type} {run} {c : abi.Invocation isa α Code run} :
    Linked c → abi.Sound c

end rind.x86_64
