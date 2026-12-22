module
public import Rind.Aarch64.Generated.AssemblyLinked
@[expose] public section

/- The generated Montgomery invocation mentions SailRun and SailCT.
Keep those imports local to the assembly wrappers, outside the VG tables. -/
open Aeneas Aeneas.Std VG
namespace rind.aarch64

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

end rind.aarch64
