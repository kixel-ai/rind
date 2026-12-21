module
public import Rind.X86_64.KeccakTranspose
public import Rind.X86_64.Funs
public import Rind.X86_64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.slhdsa
set_option linter.dupNamespace false

namespace rind.x86_64

/-- The eight-way SHA-256 compression's assembly, which `Sha256x8Binding` states. -/
opaque low.x86_64.sha256x8.compress :
  Array (Array U32 8#usize) 8#usize → Array (Array U8 64#usize) 8#usize → Array U32 520#usize →
    Result (Array (Array U32 8#usize) 8#usize)

/-- The 24 rounds' assembly, which `KeccakPermuteBinding` states. -/
opaque low.x86_64.sha3_keccak4x_avx2.permute :
  Array core.core_arch.x86.__m256i 25#usize → Array U64 104#usize →
    Result (Array core.core_arch.x86.__m256i 25#usize)

/-- The shared four-state transpose and digest store, bound by `KeccakStoreBinding`. -/
opaque low.x86_64.sha3_keccak4x_avx2.transpose_and_store :
  Array (Array U8 32#usize) 4#usize → Array core.core_arch.x86.__m256i 4#usize →
    Result (Array (Array U8 32#usize) 4#usize)

end rind.x86_64
