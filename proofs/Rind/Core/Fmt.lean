module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `[T]::fmt` is only needed to construct the Debug instance for
`assert_eq!`. Leave it opaque. The order proofs establish equality before
any failure formatting could run. -/
opaque Slice.Insts.CoreFmtDebug.fmt {T : Type} (inst : core.fmt.Debug T) :
  Slice T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

/-- `Formatter::debug_c_like_enum_write_str`, which `derive(Debug)` calls for a
fieldless enum with the names of all its variants and the offset of this one's:
written as Aeneas's library writes `Formatter::write_str`, a formatter that
records nothing. -/
def core.fmt.Formatter.debug_c_like_enum_write_str (fmt : core.fmt.Formatter) (_names : Str)
    (_offset : Std.Usize) : Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  Std.Result.ok (.Ok (), fmt)
