module
public import Aeneas
public import Rind.CoreLittleEndian
public import Rind.Xmd.Model
public import Rind.SumPasses
public import Rind.X86_64.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the x86_64 base translation leaves opaque, beside the
eight-way Keccak-f's `set_row`, which this file models by hand, quoting its
Rust. No proof assumes anything about them beyond what
`Rind.X86_64.S2nBignum`, `Rind.X86_64.S2nSha3`, `Rind.X86_64.AwsLc`,
`Rind.X86_64.CtEqual`, and `Rind.X86_64.Sha256Shaext` state, and what each
theorem takes as a hypothesis.
-/

namespace rind.x86_64

/-- Adapt the translation's XMD trait to the shared, quote-checked loop. The
three digest implementations write into a 64-byte buffer and return its prefix. -/
def xmdTraitOps {C : Type} (inst : mid.hash_to_curve.Xmd C) (B L : Usize) : rind.xmd.Ops C where
  blockSize := B.val
  digestSize := L.val
  new := inst.new
  update := fun c b =>
    let bytes := b.map (@UScalar.mk UScalarTy.U8)
    if h : bytes.length ≤ Usize.max then inst.update c (Slice.from bytes h) else fail .panic
  finish := fun c => do
    let buf ← inst.finish_into c (Array.repeat 64#usize 0#u8)
    ok ((buf.val.take L.val).map (·.bv))

def mid.hash_to_curve.expand_message_xmd {C : Type} (inst : mid.hash_to_curve.Xmd C)
    (msg : Slice (Slice U8)) (dst out : Slice U8) :
    Result ((core.result.Result Unit error.Error) × Slice U8) := do
  let b ← inst.BLOCK
  let l ← inst.OUTPUT
  let result ← rind.xmd.expandMessageXmd (xmdTraitOps inst b l)
    (msg.val.map (fun part => part.val.map (·.bv))) (dst.val.map (·.bv)) (out.val.map (·.bv))
  match result with
  | .wrongLength _ => ok (.Err .WrongLength, out)
  | .written bytes =>
    let dst := bytes.map (@UScalar.mk UScalarTy.U8)
    if h : dst.length ≤ Usize.max then ok (.Ok (), Slice.from dst h) else fail .panic

/-- `sum_passes`, through `Rind.SumPasses`'s quoted model of its loop, over the
caller's iterator and the translated `SumPass` instance. -/
def mid.sum_passes {S T2 P Sc T Sm : Type _} (SumPassInst : mid.SumPass S P Sc T Sm)
    (iterInst : core.iter.traits.iterator.Iterator T2 (P × Sc)) (terms : T2) : Result Sm :=
  rind.publicSum.Ops.sumPasses
    { next := iterInst.next, term := SumPassInst.term, carry := SumPassInst.carry,
      few := SumPassInst.few, pass := SumPassInst.pass } terms

/-! s2n-bignum's SHA-3 and shared slice routines, transliterated to inline assembly. -/

opaque low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.x86_64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.x86_64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

opaque low.x86_64.bignum_mux.bignum_mux_unchecked
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_modadd.bignum_modadd_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_demont.bignum_demont_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_modinv.bignum_modinv_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.x86_64.bignum_montifier.bignum_montifier_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.x86_64.bignum_montmul.bignum_montmul_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_modsub.bignum_modsub_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

/-! OpenSSL's and aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.x86_64.sha512.compress_avx2
  :
  low.x86_64.cpu.HaveAvx2 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_avx
  :
  low.x86_64.cpu.HaveAvx → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

opaque low.x86_64.hmac_vg.sha384
  : Slice Std.U8 → Result (Option (Array Std.U64 8#usize × Array Std.U64 8#usize))

opaque low.x86_64.hmac_vg.sha512
  : Slice Std.U8 → Result (Option (Array Std.U64 8#usize × Array Std.U64 8#usize))

/-! The constant-time compares behind `low::generic::ct_equal`, whose inline
assembly `Rind.X86_64.CtEqual` states HOL Light's theorems about. -/

opaque low.x86_64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.x86_64.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

opaque low.x86_64.cpu.HaveAvx512Vl.check : Result (Option low.x86_64.cpu.HaveAvx512Vl)

/-! The eight-way AVX-512 Keccak-f's store of one vector to a state's lanes,
which goes through a raw pointer, modelled by hand. `admin/prove` fails unless
this quote is still that Rust:

```rust
fn set_row(s: &mut [u64; 25], i: usize, v: __m512i) {
    // SAFETY: the eight lanes are 64 bytes, exactly the width of one `__m512i`.
    unsafe { _mm512_storeu_si512(s[i..i + 8].as_mut_ptr().cast(), v) }
}

```

The slice `s[i..i + 8]` panics unless `i + 8 ≤ 25`, and an unaligned store
writes `v`'s 64-bit elements to it in order, element 0 first. -/

/-- `set_row`: lanes `i` to `i + 7` of `s` replaced by `v`'s elements. -/
def low.x86_64.sha3_keccak8_f1600.set_row (s : Array Std.U64 25#usize) (i : Std.Usize)
    (v : core.core_arch.x86.__m512i) : Result (Array Std.U64 25#usize) :=
  if h : i.val + 8 ≤ 25 then
    ok (Array.make 25#usize (s.val.take i.val ++ (List.range 8).map (fun k => ⟨rind.simd.lane64x8 v k⟩) ++
      s.val.drop (i.val + 8)) (by simp; omega))
  else fail .panic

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

/-- `ZeroableRef::new`, as `Rind.X86_64.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block that hands the compiler back its operand unseen, so the
value itself, as `core.hint.black_box` is. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word: the
identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block that hands the compiler back its operand unseen, so the
value itself, as `core.hint.black_box` is. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word: the
identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.x86_64.sha512.path : Result low.x86_64.sha512.Path

opaque low.x86_64.cpu.HaveBmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi2Adx)

opaque low.x86_64.cpu.HaveAvx2.check : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveSha256.check : Result (Option low.x86_64.cpu.HaveSha256)

opaque low.x86_64.cpu.HaveSsse3.check : Result (Option low.x86_64.cpu.HaveSsse3)

/-- The SHA-1 and SHA-256 routines the CPU runs, each picked once. -/
opaque low.x86_64.sha1_mux.path : Result low.x86_64.sha1_mux.Path

opaque low.x86_64.sha256_mux.path : Result low.x86_64.sha256_mux.Path

/-! SHA-1 and SHA-256's block and finishing functions. `Rind.X86_64.ShaBlocks` states SHA-1's
contracts as hypotheses, and `Rind.X86_64.Sha256Shaext` SHA-256's as axioms restating their
HOL Light proofs. SHA-1's block function is its whole dispatch, which `Sha1Blocks` states as
one. `finish_padded` is `sha256_finish_shaext`'s `asm!` block, below its padding. -/

opaque low.x86_64.sha1_mux.sha1_compress_blocks
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_padded_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → Array Std.U8 8#usize → low.x86_64.cpu.HaveSha1 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_shaext
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.finish_padded
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.sha256.Padded → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U8 32#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx2
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_ssse3
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSsse3 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! `ReuseCache`, the verifying keys' caches of P, ..., 15P and 17P, ...,
31P, the signing key's of its encoded public key, and ML-DSA's verifying
key's of its expansion: `Rind.ReuseCache`'s quoted model. -/

abbrev low.generic.reuse_cache.ReuseCache.new {T : Type}
    (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.new coredefaultDefaultInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build_now {T T1 : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build_now coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build {T T1 : Type}
    (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.Insts.CoreCloneClone.clone {T : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.clone coredefaultDefaultInst

/-! MD5, which no proof covers. -/

opaque mid.md5.Md5State.new : Result mid.md5.Md5State

opaque mid.md5.Md5State.finish_with
  : mid.md5.Md5State → Slice Std.U8 → Result (Array Std.U8 16#usize)

opaque mid.md5.Md5Context.new : Result mid.md5.Md5Context

opaque mid.md5.Md5Context.update : mid.md5.Md5Context → Slice Std.U8 → Result mid.md5.Md5Context

opaque mid.md5.Md5Context.finish : mid.md5.Md5Context → Result (Array Std.U8 16#usize)

opaque mid.md5.Md5Context.Insts.CoreCloneClone.clone : mid.md5.Md5Context → Result mid.md5.Md5Context

/-! Error conversions from `Rind.Der` to this target's error enums. -/

/-- A `high::asn1::Error` of `Rind.Der`'s, as this translation's. -/
def asn1ErrOfDer : rind.der.high.asn1.Error → high.asn1.Error
  | .UnexpectedTag => .UnexpectedTag
  | .UnexpectedEof => .UnexpectedEof
  | .UnexpectedTrailingData => .UnexpectedTrailingData
  | .NonCanonicalEncoding => .NonCanonicalEncoding
  | .UnhandledEnumValue => .UnhandledEnumValue
  | .IntegerOutOfRange => .IntegerOutOfRange
  | .IllegalNull => .IllegalNull
  | .UnsupportedLargeObjectId => .UnsupportedLargeObjectId
  | .UnsupportedLargeObjectLength => .UnsupportedLargeObjectLength
  | .UnhandledBitString => .UnhandledBitString

/-- A `KeyFormatError` of `Rind.Der`'s, as this translation's. -/
def keyErrOfDer : rind.der.error.KeyFormatError → error.KeyFormatError
  | .Asn1 e => .Asn1 (asn1ErrOfDer e)
  | .WrongLength => .WrongLength
  | .LeadingZero => .LeadingZero
  | .Compressed => .Compressed
  | .PointEncoding => .PointEncoding
  | .NotOnCurve => .NotOnCurve
  | .SmallOrder => .SmallOrder
  | .ScalarOutOfRange => .ScalarOutOfRange
  | .RsaModulus => .RsaModulus
  | .RsaExponent => .RsaExponent
  | .RsaPrimes => .RsaPrimes
  | .MultiPrimeRsa => .MultiPrimeRsa
  | .MlKemModulus => .MlKemModulus
  | .MlDsaSecretKey => .MlDsaSecretKey
  | .MismatchedMlDsaSeed => .MismatchedMlDsaSeed
  | .UnsupportedPkcs8Version => .UnsupportedPkcs8Version
  | .MismatchedPkcs8Algorithm => .MismatchedPkcs8Algorithm
  | .MismatchedPkcs8Parameters => .MismatchedPkcs8Parameters
  | .MismatchedPkcs8PublicKey => .MismatchedPkcs8PublicKey
  | .MismatchedPublicKey => .MismatchedPublicKey
  | .MismatchedRsaComponents => .MismatchedRsaComponents
  | .MismatchedSec1Curve => .MismatchedSec1Curve
  | .MismatchedSec1PublicKey => .MismatchedSec1PublicKey
  | .MismatchedSpkiAlgorithm => .MismatchedSpkiAlgorithm
  | .DuplicateIdentifier => .DuplicateIdentifier
  | .UnknownIdentifier => .UnknownIdentifier
  | .MismatchedCommitments => .MismatchedCommitments
  | .UnknownPkcs8Algorithm => .UnknownPkcs8Algorithm
  | .UnsupportedCurve => .UnsupportedCurve
  | .X25519CannotSign => .X25519CannotSign

/-- An `Error` of `Rind.Der`'s, as this translation's. -/
def errOfDer : rind.der.error.Error → error.Error
  | .WrongLength => .WrongLength
  | .KeyRejected e => .KeyRejected (keyErrOfDer e)
  | .BadSignature => .BadSignature
  | .DecryptFailed => .DecryptFailed
  | .RngFailed => .RngFailed
  | .NotEqual => .NotEqual
  | .Fault => .Fault
  | .MessageLimitReached => .MessageLimitReached
  | .Unsupported => .Unsupported
  | .OutOfMemory => .OutOfMemory

end rind.x86_64
