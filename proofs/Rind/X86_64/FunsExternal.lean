module
public import Rind.Core.Basic
public import Rind.Core.Num
public import Rind.Core.Random
public import Rind.Hide
public import Rind.X86_64.Types
public import Rind.Core.Fmt
public import Rind.X86_64.Bignum.FunsExternal
public import Rind.X86_64.Hash.FunsExternal



-- quote: rind/src/low/generic/zeroise.rs|pub(crate) fn zeroise<

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-!
The rind functions the x86_64 translation leaves opaque. No proof
assumes anything about them beyond what
`Rind.X86_64.S2nBignum`, `Rind.X86_64.AwsLc`, `Rind.X86_64.ValeAesGcm`,
and `Rind.X86_64.VgChaCha20` state for s2n-bignum's, aws-lc's, Vale's, and
pyca/verified-garbage's routines, what
`Rind.X86_64.CtEqualBindings` states for the 16-byte constant-time compare, and what each theorem
takes as a hypothesis.
-/

namespace rind.x86_64

/-- Whether rind's modeled build targets `x86_64-unknown-linux-gnu`, whose
assembly objects `admin/prove` checks. This is a build fact. -/
opaque build.isLinuxGnu : Result Bool

/-! The 16-byte constant-time compare behind `low::generic::ct_equal`, whose
inline assembly `Rind.X86_64.CompareAsm` proves in Lean. -/

opaque low.x86_64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

opaque low.x86_64.cpu.HaveAvx512Vl.check : Result (Option low.x86_64.cpu.HaveAvx512Vl)

/-! The wipe, which writes zeros over a slice through raw pointers, which Aeneas
cannot translate, so this models it: it returns, leaving the zeros `wiped`
stands for. `admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

```
-/

/-- What `zeroise` leaves in `v`: all-bits-zero, which `Zeroable` makes a
valid `T` but cannot name, so it is opaque, its value `v` only witnessing
that it has one. No proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.x86_64.cpu.HaveBmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi2Adx)

opaque low.x86_64.cpu.HaveAdxForVg.check
  : Result (Option low.x86_64.cpu.HaveAdxForVg)

opaque low.x86_64.cpu.HaveIfmaForCurves.check
  : Result (Option low.x86_64.cpu.HaveIfmaForCurves)

opaque low.x86_64.cpu.HaveAvx512ForVgMlKem.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForVgMlKem)

opaque low.x86_64.cpu.HaveAvx.check : Result (Option low.x86_64.cpu.HaveAvx)

opaque low.x86_64.cpu.HaveAvx2.check : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveSha256.check : Result (Option low.x86_64.cpu.HaveSha256)

opaque low.x86_64.cpu.HaveAvx2.check_edwards25519 : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveAvx2.check_ed25519_verify : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveSsse3.check : Result (Option low.x86_64.cpu.HaveSsse3)

end rind.x86_64
