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

/- Extern calls awaiting operand extraction. Keep each family closed and
separate: an axiom depends on every constructor of its input relation. -/

inductive Argon2Linked : {α : Type} → abi.Call I α → Prop where
  | argon2 (sha x y out) : Argon2Linked (argon2.invocation sha x y out)

inductive AesGcmLinked : {α : Type} → abi.Call I α → Prop where
  | gcm192 (enc) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec keys table)
      (h0 : 0 < blocks.length) (hn : blocks.length < 2 ^ 57) :
      AesGcmLinked (gcm8x192.invocation enc blocks tag ivec keys table)

inductive PointSelectLinked : {α : Type} → abi.Call I α → Prop where
  | pointSelect (z : Std.Array U64 18#usize) (table : Slice U64) (index : U8)
      (size : table.length = 288) : PointSelectLinked (pointSelect.call z table index)

/- Rust enters each linked program with its declared arguments, permissions
and stack space and observes its output locations. Execution, frame and
readback correctness remain proof obligations of each wrapper. -/
axiom aapcs64_call.chacha20poly1305 {isa α Code run} {c : abi.Invocation isa α Code run} :
    ChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.compare {isa α Code run} {c : abi.Invocation isa α Code run} :
    CompareLinked c → abi.Sound c
axiom aapcs64_call.mixadd {isa α Code run} {c : abi.Invocation isa α Code run} :
    MixAddLinked c → abi.Sound c
axiom aapcs64_call.mldsa {isa α Code run} {c : abi.Invocation isa α Code run} :
    MlDsaLinked c → abi.Sound c
axiom aapcs64_call.rsamont {isa α Code run} {c : abi.Invocation isa α Code run} :
    RsaMontLinked c → abi.Sound c

axiom aapcs64_call.vgchacha20 {α} {c : abi.Call VG.AArch64.isa α} :
    VgChaCha20Linked c → abi.Sound c
axiom aapcs64_call.vgchacha20poly1305 {α} {c : abi.Call VG.AArch64.isa α} :
    VgChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.vgrsa {α} {c : abi.Call VG.AArch64.isa α} :
    VgRsaLinked c → abi.Sound c
axiom aapcs64_call.vgsha512 {α} {c : abi.Call VG.AArch64.isa α} :
    VgSha512Linked c → abi.Sound c
axiom aapcs64_call.vgpbkdf2 {α} {c : abi.Call VG.AArch64.isa α} :
    VgPbkdf2Linked c → abi.Sound c
axiom aapcs64_call.vgp256 {α} {c : abi.Call VG.AArch64.isa α} :
    VgP256Linked c → abi.Sound c
axiom aapcs64_call.vgp384 {α} {c : abi.Call VG.AArch64.isa α} :
    VgP384Linked c → abi.Sound c

axiom aapcs64_call.aesgcm {α} {c : abi.Call I α} :
    AesGcmLinked c → abi.Sound c
axiom aapcs64_call.argon2 {α} {c : abi.Call I α} :
    Argon2Linked c → abi.Sound c
axiom aapcs64_call.pointselect {α} {c : abi.Call I α} :
    PointSelectLinked c → abi.Sound c

end rind.aarch64
