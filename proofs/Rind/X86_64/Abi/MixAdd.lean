module
public import Rind.X86_64.Generated.MixAddLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.mixadd {α} [abi.Layout α] {c : kraken.MemoryBlock α} :
    MixAddLinked c → c.Sound

end rind.x86_64
