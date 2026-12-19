module
public import Rind.BytesLayout
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.Generated.AssemblyLinked
public import Rind.Aarch64.ChaCha20Poly1305Layout
public import Rind.Aarch64.ChaCha20.FunsExternal
public import Rind.Aarch64.AesGcm192Binding
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.aarch64
open rind.aarch64.asm

section ManualLinked

/- All remaining manual wrappers call extern functions. The inline asm!
blocks use the generated operand and clobber maps in AssemblyLinked. -/

namespace chacha20poly1305asm

/-- The wrapper's input borrows and the stack and static layout. Bounds
on the two byte counts are discharged separately by the Rust caller. -/
structure Arguments (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad msg : Slice U8) (s : S) : Prop extends Layout s where
  n : (s.vg.gpr .x2).toNat = msg.length
  an : (s.vg.gpr .x4).toNat = aad.length
  keyBytes : keyIn s = spec.bvs key.val
  nonceBytes : nonceIn s = spec.bvs nonce.val
  adBytes : aadIn s = spec.bvs aad.val
  msgBytes : msgIn s = spec.bvs msg.val

open Rind.AArch64.ChaCha20Poly1305
open rind.aarch64.chacha20.low.aarch64.chacha20poly1305

/-- Both calls overwrite the slice and the first sixteen bytes of Data. -/
def invocation (isSeal : Bool) (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad msg : Slice U8) : abi.Call I (Std.Array U8 16#usize × Slice U8) where
  rust := (if isSeal then seal_aws_lc else open_aws_lc) key nonce aad msg
  code := if isSeal then sealProg else openProg
  entry := Arguments key nonce aad msg
  frame := fun s u => VG.AArch64.abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
    ∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
      u.vg.mem a = s.vg.mem a
  output := fun s u r => r.2.length = msg.length ∧
    memoryBytes u.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat = spec.bvs r.2.val ∧
    memoryBytes u.vg.mem (s.vg.gpr .x5) 16 = spec.bvs r.1.val

end chacha20poly1305asm

/-- Extern calling conventions awaiting operand extraction. -/
inductive ManualLinked : {α : Type} → abi.Call I α → Prop where
  | gcm192 (enc) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec keys table)
      (h0 : 0 < blocks.length) (hn : blocks.length < 2 ^ 57) :
      ManualLinked (gcm8x192.invocation enc blocks tag ivec keys table)
  | aead (isSeal key nonce) (aad msg : Slice U8) (ha : aad.length < 2 ^ 63) (hm : msg.length < 2 ^ 62) :
      ManualLinked (chacha20poly1305asm.invocation isSeal key nonce aad msg)

end ManualLinked

/-- The two generators and the remaining extern calls exhaust the allowed
programs, execution relations and layouts. -/
inductive Linked : {isa : ISA} → {α Code : Type} → {run : Code → isa.State → List Leak → isa.State → Prop} →
    abi.Invocation isa α Code run → Prop where
  | assembly {isa α Code run} {c : abi.Invocation isa α Code run} : AssemblyLinked c → Linked c
  | vg {α} {c : abi.Call VG.AArch64.isa α} : VgLinked c → Linked c
  | manual {α} {c : abi.Call I α} : ManualLinked c → Linked c

/-- Rust enters the linked AArch64 code with its declared arguments,
permissions and stack space, and observes its specified output locations. -/
axiom aapcs64_call {isa : ISA} {α Code : Type} {run} {c : abi.Invocation isa α Code run} :
    Linked c → abi.Sound c

end rind.aarch64
