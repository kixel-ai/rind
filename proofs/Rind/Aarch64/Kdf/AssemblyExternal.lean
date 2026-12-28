module
public import Rind.Aarch64.Types
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

/-- pyca/verified-garbage's PBKDF2 routines, behind their Rust wrapper,
`Pbkdf2::derive`, whose contracts `Rind.Aarch64.VgPbkdf2` states. The
iteration count is the `u32` its `NonZeroU32` holds. -/
opaque low.aarch64.pbkdf2_vg.Pbkdf2.derive
  : low.aarch64.pbkdf2_vg.Pbkdf2 → Slice Std.U8 → Slice Std.U8 → Std.U32 → Slice Std.U8 →
    Result (Slice Std.U8)

end rind.aarch64
