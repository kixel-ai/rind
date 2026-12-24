module
public import Rind.BytesLayout
public import Rind.Aarch64.Generated.VgLinked
public import Rind.Aarch64.Generated.AssemblyLinked
@[expose] public section

open Aeneas Aeneas.Std VG
namespace rind.aarch64
open rind.aarch64.asm

/- Extern calls awaiting operand extraction. Keep each family closed and
separate: an axiom depends on every constructor of its input relation. -/

/- Rust enters each linked program with its declared arguments, permissions
and stack space and observes its output locations. Execution, frame and
readback correctness remain proof obligations of each wrapper. -/
axiom aapcs64_call.chacha20poly1305 {σ ω α Code run} {c : abi.Invocation σ ω α Code run} :
    ChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.compare {α} {c : aapcs64.Call α} :
    CompareLinked c → abi.Sound c
axiom aapcs64_call.mixadd {α} {c : aapcs64.Call α} :
    MixAddLinked c → abi.Sound c
axiom aapcs64_call.mldsa {α} {c : aapcs64.Call α} :
    MlDsaLinked c → abi.Sound c
axiom aapcs64_call.rsamont {α} {c : aapcs64.Call α} :
    RsaMontLinked c → abi.Sound c

axiom aapcs64_call.vgchacha20 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Linked c → abi.Sound c
axiom aapcs64_call.vgchacha20poly1305 {α} {c : ArmPilot.Routine.VgCall α} :
    VgChaCha20Poly1305Linked c → abi.Sound c
axiom aapcs64_call.vgrsa {α} {c : aapcs64.Call α} :
    VgRsaLinked c → abi.Sound c
axiom aapcs64_call.vgsha512 {α} {c : ArmPilot.Routine.VgCall α} :
    VgSha512Linked c → abi.Sound c
axiom aapcs64_call.vgpbkdf2 {α} {c : ArmPilot.Routine.VgCall α} :
    VgPbkdf2Linked c → abi.Sound c
axiom aapcs64_call.vgp256 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP256Linked c → abi.Sound c
axiom aapcs64_call.vgp384 {α} {c : ArmPilot.Routine.VgCall α} :
    VgP384Linked c → abi.Sound c

axiom aapcs64_call.aes {α} {c : aapcs64.Call α} :
    AesLinked c → abi.Sound c
axiom aapcs64_call.aesgcm {α} {c : aapcs64.Call α} :
    AesGcmLinked c → abi.Sound c
axiom aapcs64_call.aesgcmshort {α} {c : aapcs64.Call α} :
    AesGcmShortLinked c → abi.Sound c
axiom aapcs64_call.argon2 {α} {c : aapcs64.Call α} :
    Argon2Linked c → abi.Sound c
axiom aapcs64_call.ghashneon {α} {c : aapcs64.Call α} :
    GhashNeonLinked c → abi.Sound c
axiom aapcs64_call.ghashpmull {α} {c : aapcs64.Call α} :
    GhashPmullLinked c → abi.Sound c
axiom aapcs64_call.pointselect {α} {c : aapcs64.Call α} :
    PointSelectLinked c → abi.Sound c
axiom aapcs64_call.sha1 {α} {c : aapcs64.Call α} :
    Sha1Linked c → abi.Sound c
axiom aapcs64_call.sha256 {α} {c : aapcs64.Call α} :
    Sha256Linked c → abi.Sound c
axiom aapcs64_call.vpaes {α} {c : aapcs64.Call α} :
    VpaesLinked c → abi.Sound c

end rind.aarch64
