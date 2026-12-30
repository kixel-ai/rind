module
public import Rind.X86_64.Generated.CompareLinked
@[expose] public section

namespace rind.x86_64

axiom sysv_x86_64_call.compare {c : kraken.Block} :
    CompareLinked c → c.Sound

end rind.x86_64
