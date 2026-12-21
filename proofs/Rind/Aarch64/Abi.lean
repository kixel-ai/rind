module
public import Rind.BytesLayout
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.Generated.AssemblyLinked
public import Rind.Aarch64.AesGcm192Binding
public import Rind.Aarch64.Argon2Binding
public import Rind.Aarch64.PointSelectBinding
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.aarch64
open rind.aarch64.asm

/-- Extern calling conventions awaiting operand extraction. -/
inductive ManualLinked : {α : Type} → abi.Call I α → Prop where
  | argon2 (sha x y out) : ManualLinked (argon2.invocation sha x y out)
  | gcm192 (enc) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec keys table)
      (h0 : 0 < blocks.length) (hn : blocks.length < 2 ^ 57) :
      ManualLinked (gcm8x192.invocation enc blocks tag ivec keys table)
  | pointSelect (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8)
      (size : table.length = 288) : ManualLinked (pointSelect.call z table index)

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
