module
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Poly1305.Types
public import Rind.Aarch64.Poly1305x4Model
@[expose] public section
open Aeneas Aeneas.Std
set_option linter.dupNamespace false

namespace rind.aarch64.poly1305

/-- `run_neon`, which `Rind.Aarch64.Poly1305x4Model` models. -/
def low.aarch64.poly1305.run_neon (state : Std.Array (Std.Array U32 4#usize) 5#usize)
    (r4 r8 : Std.Array U32 5#usize) (chunks8 : Slice (Std.Array U8 128#usize))
    (extra4 : Option (Std.Array U8 64#usize)) : Result (Std.Array (Std.Array U32 4#usize) 5#usize) :=
  poly1305x4_model.run state r4 r8 chunks8 extra4

end rind.aarch64.poly1305
