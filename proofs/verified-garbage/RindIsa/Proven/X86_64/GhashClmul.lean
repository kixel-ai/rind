module
public import RindIsa.X86_64.GhashClmul
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.GhashClmul : List Proven :=
  [{ path := "rind::low::x86_64::ghash::store_block_asm", prog := GhashClmul.storeBlock, ret := plainRet,
     statics := [] }]

def blocks.GhashClmul : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::ghash::hash_blocks", GhashClmul.prog),
   ("rind::low::x86_64::ghash::key_powers", GhashClmul.keyPowers)]

end Rind.X86_64
