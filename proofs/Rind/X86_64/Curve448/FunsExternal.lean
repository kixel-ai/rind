module
public import Aeneas
public import Rind.X86_64.DerLink
public import Rind.X86_64.P448.Funs
public import Rind.Sha3
public import Rind.X86_64.Curve448.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
External functions for the standalone x86_64 Ed448 translation.

- `core.hint.black_box`, `core.bool.Bool.then_some`, `core.num.U64.wrapping_neg`,
  and `Option`'s `?` (`Try` / `FromResidual`) come from `Rind.Core` (spec-tested
  by `Rind.SpecTest.Core`).
- `low.ct.{into_secret, into_public}`, `Opaque.opaque`, and `Entry.assert_held`
  are identity / unit guards.
- `mid.sha3.Sponge` and `mid.sha3.SqueezingSponge` implement FIPS 202's
  `rind.spec.sponge` (proven in `Rind.X86_64.Sha3`).
- The AVX-512 IFMA dispatch wrappers `low.x86_64.curve448_ifma.*` are declared
  opaque here; the IFMA 10-limb arithmetic and 4-way point operations are
  modeled and quote-checked against `rind-low/src/low/x86_64/curve448_ifma.rs` in
  `Rind.X86_64.Curve448Ifma`. The precomputed basepoint tables in
  `low.generic.curve448_tables` are extracted directly by Aeneas into `Funs.lean`
  and proven unconditionally in `Rind.X86_64.Curve448Tables`.
-/

namespace rind.x86_64.curve448

opaque low.generic.zeroise.zeroise_value {T : Type _} (inst : low.generic.zeroise.Zeroable T) : T → Result T

/-- The point's `zeroable!` check, opaque as the field's is. The compiler
evaluates it, and no proof reads it. -/
opaque low.generic.curve448.TwistedPoint.Insts.RindLowGenericZeroiseZeroable.ZERO_VALID :
  Result Unit

/-- Table selection uses the same translated zero test as field equality. -/
abbrev low.ct.is_zero := rind.x86_64.p448.low.ct.is_zero

def low.ct.into_secret {T : Type _} (x : T) : Result T := ok x

def low.ct.into_public {T : Type _} (x : T) : Result T := ok x

def U64.Insts.RindLowCtOpaque.opaque (x : Std.U64) : Result Std.U64 := ok x

def U8.Insts.RindLowCtOpaque.opaque (x : Std.U8) : Result Std.U8 := ok x

def low.entry.Entry.assert_held : Result Unit := ok ()

def low.entry.Entry.new_public : Result low.entry.Entry := ok {}

def low.entry.Entry.new_secret : Result low.entry.Entry := ok {}

def mid.sha3.Sponge.new (R : Std.Usize) (PAD : Std.U8) : Result (mid.sha3.Sponge R PAD) :=
  ok ⟨[]⟩

def mid.sha3.Sponge.absorb {R : Std.Usize} {PAD : Std.U8}
    (s : mid.sha3.Sponge R PAD) (data : Slice Std.U8) : Result (mid.sha3.Sponge R PAD) :=
  ok ⟨s.absorbed ++ data.val.map (·.bv)⟩

def mid.sha3.Sponge.finish {R : Std.Usize} {PAD : Std.U8}
    (s : mid.sha3.Sponge R PAD) : Result (mid.sha3.SqueezingSponge R) :=
  ok ⟨PAD.bv, s.absorbed, 0⟩

def mid.sha3.SqueezingSponge.squeeze {R : Std.Usize}
    (s : mid.sha3.SqueezingSponge R) (out : Slice Std.U8) :
    Result ((mid.sha3.SqueezingSponge R) × (Slice Std.U8)) :=
  let full := rind.spec.sponge R.val s.pad s.absorbed (s.squeezed + out.length)
  let chunk := (full.drop s.squeezed).map fun b => @UScalar.mk UScalarTy.U8 b
  if h : chunk.length ≤ Usize.max then
    ok (⟨s.pad, s.absorbed, s.squeezed + out.length⟩, Slice.from chunk h)
  else
    fail .panic

opaque low.x86_64.curve448_ifma.ed448_base_mul_compress :
  Std.Array Std.U8 57#usize → Std.Array Std.U8 56#usize → Result (Std.Array Std.U8 57#usize)

opaque low.x86_64.curve448_ifma.ed448_base_mul_keypair :
  Std.Array Std.U8 56#usize → Result ((Std.Array Std.U8 57#usize) × low.generic.curve448.TwistedPoint)

opaque low.x86_64.curve448_ifma.ed448_verify_vartime :
  low.generic.curve448.TwistedPoint → Std.Array Std.U8 57#usize → Std.Array Std.U8 56#usize →
    Std.Array Std.U8 56#usize → Result Bool

end rind.x86_64.curve448
