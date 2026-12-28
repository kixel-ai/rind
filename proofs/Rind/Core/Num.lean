module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `usize::div_ceil`, which panics on a zero divisor. -/
def core.num.Usize.div_ceil (a b : Std.Usize) : Result Std.Usize :=
  if h : b.val = 0 then fail .panic
  else ok (UScalar.ofNatCore ((a.val + b.val - 1) / b.val) (by
    have ha := a.hBounds
    apply Nat.div_lt_of_lt_mul
    obtain ⟨c, hc⟩ : ∃ c, b.val = c + 1 := ⟨b.val - 1, by omega⟩
    generalize (2 : Nat) ^ UScalarTy.Usize.numBits = N at ha ⊢
    rw [hc, show a.val + (c + 1) - 1 = a.val + c by omega]
    nlinarith [Nat.mul_le_mul_left c (show 1 ≤ N by omega)]))

/-- `i16::wrapping_neg`: the negation modulo 2^16. -/
def core.num.I16.wrapping_neg (x : Std.I16) : Result Std.I16 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `i32::wrapping_neg`: the negation modulo 2^32. -/
def core.num.I32.wrapping_neg (x : Std.I32) : Result Std.I32 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u8::wrapping_neg` computes negation modulo 2^8. -/
def core.num.U8.wrapping_neg (x : Std.U8) : Result Std.U8 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u32::wrapping_neg` computes negation modulo 2^32. -/
def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `u64::wrapping_neg`: the negation modulo 2^64. -/
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 :=
  Std.Result.ok ⟨-x.bv⟩

/-- `usize::wrapping_neg` negates modulo the machine word size. -/
def core.num.Usize.wrapping_neg (x : Std.Usize) : Result Std.Usize :=
  ok ⟨-x.bv⟩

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

/-- `<&u64 as Shr<usize>>::shr`, which overflows for a shift of 64 or more,
as `u64`'s own does. -/
def Shared0U64.Insts.CoreOpsBitShrUsizeU64.shr (x : Std.U64) (y : Std.Usize) : Result Std.U64 :=
  x >>> y

/-- `<&u8 as BitAnd<u8>>::bitand`. -/
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (x y : Std.U8) : Result Std.U8 :=
  Std.Result.ok (x &&& y)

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
