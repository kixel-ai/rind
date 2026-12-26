module
public import Rind.AssemblyAxiom
public import Rind.X86_64.Argon2Avx2Binding
public import Rind.X86_64.Argon2Ssse3Binding
public import Rind.X86_64.Argon2Avx512Binding
public import RindIsa.Proven.X86_64.Argon2
@[expose] public section

namespace rind.x86_64

open Aeneas Aeneas.Std VG
open rind.x86_64.asm

inductive Argon2Linked : {α : Type} → abi.Call I α → Prop where
  | argon2 (x y out) : Argon2Linked (argon2avx2asm.invocation x y out)
  | argon2Ssse3 (x y out) : Argon2Linked (argon2ssse3asm.invocation x y out)
  | argon2Avx512 (x y out) : Argon2Linked (argon2avx512asm.invocation x y out)

-- Pin the programs used by these hand-written calls to the release inventory.
example : (registered_program% "rind::low::x86_64::argon2::compress_avx2_asm") =
    Rind.X86_64.Argon2Avx2.prog := rfl
example : (registered_program% "rind::low::x86_64::argon2_avx512::compress_avx512_asm") =
    Rind.X86_64.Argon2Avx512.prog := rfl
example : (registered_program% "rind::low::x86_64::argon2_ssse3::compress_ssse3_asm") =
    Rind.X86_64.Argon2Ssse3.prog := rfl

axiom sysv_x86_64_call.argon2 {α} {c : abi.Call I α} :
    Argon2Linked c → abi.Sound c

end rind.x86_64
