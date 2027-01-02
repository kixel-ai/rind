module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `[T]::fmt` is only needed to construct the Debug instance for
`assert_eq!`. Leave it opaque. The order proofs establish equality before
any failure formatting could run. -/
opaque Slice.Insts.CoreFmtDebug.fmt {T : Type} (inst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-- Only derived Debug code calls this formatter. No proof uses its output. -/
opaque core.fmt.Formatter.debug_c_like_enum_write_str :
  core.fmt.Formatter → Str → Std.Usize → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)
