module
public import Rind.Core.Basic
public import Rind.Core.Num
public import Rind.Core.Random
public import Rind.Hide
public import Rind.Aarch64.Types
public import Rind.Core.Fmt
public import Rind.Aarch64.Bignum.FunsExternal
public import Rind.Aarch64.Hash.FunsExternal


@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
The rind functions the aarch64 translation leaves opaque.
Kernel replay checks the axioms each proof assumes about them.
The family witness checks cover assumptions passed as hypotheses. `Rind.Aarch64.RsaMont` states the contract for
`bn_mul_mont`.
-/

namespace rind.aarch64

/-! The wipe a drop runs, which no theorem calls. -/

opaque low.generic.zeroise.zeroise
  {T : Type _} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-- `ZeroableRef::get`, which panics only on a wiped value, and only a drop
wipes one: its value. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (r : low.generic.zeroise.ZeroableRef T) :
    Result T :=
  ok r

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.aarch64.cpu.HaveSha3.check : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.check_fast : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone.clone
  : low.aarch64.cpu.HaveSha3 → Result low.aarch64.cpu.HaveSha3

opaque low.aarch64.cpu.HaveCryptoExt.check : Result (Option low.aarch64.cpu.HaveCryptoExt)

/-! The 16-byte constant-time compare behind `low::generic::ct_equal`, whose
inline assembly `Rind.Aarch64.CompareAsm` proves and `CtEqualBindings` uses. -/

opaque low.aarch64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

end rind.aarch64
