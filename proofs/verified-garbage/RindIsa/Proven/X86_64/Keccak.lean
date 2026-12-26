module
public import RindIsa.X86_64.KeccakLanes
public import RindIsa.X86_64.KeccakPermute
public import RindIsa.X86_64.S2nKeccak
public import RindIsa.X86_64.S2nKeccak4
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def blocks.Keccak : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::sha3_keccak4x_avx2::permute", KeccakPermute.prog),
   ("rind::low::x86_64::sha3_keccak_lanes::permute4", KeccakLanes.permute4),
   ("rind::low::x86_64::sha3_keccak_lanes::permute8", KeccakLanes.permute8),
   ("rind::low::x86_64::sha3_keccak_lanes::absorb8", KeccakLanes.absorb8),
   ("rind::low::x86_64::sha3_keccak_lanes::digests4", KeccakLanes.digests4),
   ("rind::low::x86_64::sha3_keccak_lanes::digests8", KeccakLanes.digests8),
   ("rind::low::x86_64::sha3_keccak_lanes::interleave", KeccakLanes.interleave),
   ("rind::low::x86_64::sha3_keccak_lanes::deinterleave", KeccakLanes.deinterleave),
   ("rind::low::x86_64::sha3_keccak_f1600::sha3_keccak_f1600", S2nKeccak.prog),
   ("rind::low::x86_64::sha3_keccak4_f1600_alt::sha3_keccak4_f1600", S2nKeccak4.prog)]

end Rind.X86_64
