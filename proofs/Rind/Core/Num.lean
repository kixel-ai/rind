module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- Aeneas's `usize::div_ceil` as natural-number division, the form the proofs use. -/
theorem rind.div_ceil_eq (a b : Std.Usize) :
    core.num.Usize.div_ceil a b = if h : b.val = 0 then fail .divisionByZero
      else ok (UScalar.ofNatCore ((a.val + b.val - 1) / b.val) (by
        rw [← Nat.ceilDiv_eq_add_pred_div]
        exact Nat.lt_of_le_of_lt ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero h)).2
          (Nat.le_mul_of_pos_left a.val (Nat.pos_of_ne_zero h))) a.hBounds)) := by
  simp only [core.num.Usize.div_ceil, UScalar.div_ceil, Nat.ceilDiv_eq_add_pred_div]

/-! Rust negates as `0.wrapping_sub(x)`, which the proofs read as `-x`. -/

theorem rind.u8_zero_sub (x : Std.U8) : core.num.U8.wrapping_sub 0#u8 x = ⟨-x.bv⟩ :=
  congrArg UScalar.mk (BitVec.zero_sub x.bv)

theorem rind.u32_zero_sub (x : Std.U32) : core.num.U32.wrapping_sub 0#u32 x = ⟨-x.bv⟩ :=
  congrArg UScalar.mk (BitVec.zero_sub x.bv)

theorem rind.u64_zero_sub (x : Std.U64) : core.num.U64.wrapping_sub 0#u64 x = ⟨-x.bv⟩ :=
  congrArg UScalar.mk (BitVec.zero_sub x.bv)

theorem rind.usize_zero_sub (x : Std.Usize) : core.num.Usize.wrapping_sub 0#usize x = ⟨-x.bv⟩ :=
  congrArg UScalar.mk (BitVec.zero_sub x.bv)

theorem rind.i16_zero_sub (x : Std.I16) : core.num.I16.wrapping_sub 0#i16 x = ⟨-x.bv⟩ :=
  congrArg IScalar.mk (BitVec.zero_sub x.bv)

theorem rind.i32_zero_sub (x : Std.I32) : core.num.I32.wrapping_sub 0#i32 x = ⟨-x.bv⟩ :=
  congrArg IScalar.mk (BitVec.zero_sub x.bv)

/-- `i8::unsigned_abs`. -/
def core.num.I8.unsigned_abs (x : Std.I8) : Result Std.U8 :=
  Std.Result.ok ⟨BitVec.ofNat 8 x.val.natAbs⟩

/-- `usize::try_from(u64)`, which fails for a value past `usize::MAX`. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- `usize::next_multiple_of`: the least multiple of `b` at least `a`, which
panics for a zero `b` and, as Aeneas's arithmetic does, on overflow. -/
def core.num.Usize.next_multiple_of (a b : Std.Usize) : Result Std.Usize := do
  let r ← a % b
  if r = 0#usize then Std.Result.ok a
  else
    let d ← b - r
    a + d

/-- `u64::ilog2`, which panics for zero. -/
def core.num.U64.ilog2 (x : Std.U64) : Result Std.U32 :=
  if x.val = 0 then Std.Result.fail .panic
  else Std.Result.ok ⟨BitVec.ofNat 32 x.val.log2⟩

/-- `NonZeroU32Inner`: the `u32` a `NonZeroU32` holds. -/
abbrev core.num.niche_types.NonZeroU32Inner : Type := Std.U32

/-- `NonZero<T>`: its `T`, which Rust keeps nonzero and no proof relies on. -/
abbrev core.num.nonzero.NonZero (T : Type) (_Inner : Type) : Type := T

/-- `NonZeroU32Inner`'s `Clone`. -/
def core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone.clone
    (x : core.num.niche_types.NonZeroU32Inner) : Result core.num.niche_types.NonZeroU32Inner :=
  ok x

/-- `NonZero::get`. The unused `ZeroablePrimitive` dictionary is generated
separately inside each target's namespace. -/
def core.num.nonzero.NonZero.get {T Dictionary : Type}
    (_ : Dictionary) (x : T) :
    Result T :=
  ok x

-- Aeneas supplies the conversion functions but omits these two trait records.
def core.convert.FromU64Bool : Aeneas.Std.core.convert.From U64 Bool :=
  ⟨fun b => ok (Aeneas.Std.core.convert.num.FromU64Bool.from b)⟩

/-- `<i32 as From<u8>>::from`: the byte, zero-extended. -/
def I32.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I32 :=
  ok ⟨x.bv.setWidth _⟩

/-- `<i64 as From<u32>>::from` zero-extends the word. -/
def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok ⟨x.bv.setWidth _⟩

/-- `u8::try_from(usize)`, used to validate ML-DSA's context length. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

/-- `u16::try_from(usize)`, used to encode HPKE's `LabeledExpand` length. -/
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

/-- Unsigned wrapping division and remainder use the ordinary operations.
A zero divisor fails, where Rust panics. -/
def core.num.U32.wrapping_div (x y : Std.U32) : Result Std.U32 := x / y

def core.num.U32.wrapping_rem (x y : Std.U32) : Result Std.U32 := x % y

def core.num.U64.wrapping_rem (x y : Std.U64) : Result Std.U64 := x % y
