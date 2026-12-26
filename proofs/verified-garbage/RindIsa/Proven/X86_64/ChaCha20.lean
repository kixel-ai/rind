module
public import RindIsa.X86_64.ChaCha20Ssse3
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

namespace ChaCha20Ssse3

def path := "rind::low::x86_64::chacha20::chacha20_ctr32_ssse3_4x"

def tables : List (String × String × List (BitVec 64)) :=
  [(rotName, "rind::low::x86_64::chacha20::ROT16", rot16),
   (zeroName, "rind::low::x86_64::chacha20::ZERO", zero)]

/-- The graph's trace includes the return address read after restoring RSP. -/
def GraphCT (pre : State → Prop) (pub : State → State → Prop) : Prop :=
  ∀ s s' t t' u u', pre s → pre s' → pub s s' →
    Run (some .start) s t u → Run (some .start) s' t' u' →
    t ++ (isa.retAddrs u).map VG.Leak.addr = t' ++ (isa.retAddrs u').map VG.Leak.addr

/-- Cosimulate the pieces and the conditional branches between them. -/
def pieces : List (VG.Prog isa) :=
  order.map fun l =>
    let (body, exit) := piece l
    match exit with
    | .branch c .. => .seq body (.ite c (.block []) (.block []))
    | _ => body

end ChaCha20Ssse3

end Rind.X86_64
