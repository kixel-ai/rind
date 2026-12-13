module
public import Rind.X86_64.Funs
public import Rind.X86_64.SlhDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.slhdsa
set_option linter.dupNamespace false

namespace rind.x86_64

/-! SLH-DSA's four-way SHAKE256's pointer operations, modelled by hand: its
check that the four lanes' words are one slice, its load of four words, and
its store of a digest, which the eight-way SHAKE256 shares. `admin/prove`
fails unless this quote is still that Rust:

```rust
fn shared(l0: &[[u8; 8]], l1: &[[u8; 8]], l2: &[[u8; 8]], l3: &[[u8; 8]]) -> bool {
    core::ptr::eq(l1, l0) && core::ptr::eq(l2, l0) && core::ptr::eq(l3, l0)
}

fn row(words: &[[u8; 8]], k: usize) -> __m256i {
    // SAFETY: the four words are 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_loadu_si256(words[k..k + 4].as_ptr().cast()) }
}

pub(super) fn store(out: &mut [u8; 32], v: __m256i) {
    // SAFETY: `out` is 32 bytes, the width of one `__m256i`.
    unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
}

```

`ptr::eq` of two slices compares their addresses and lengths, so two slices
it finds equal hold the same words; where the words are equal it may answer
either way, by addresses the translation does not see, which `sameAddress`
stands for, so no proof can rely on its answer there. The slice
`words[k..k + 4]` panics unless `k + 4` is at most the words' count, and an
unaligned load reads its four words as 64-bit elements in order,
little-endian, word `k` in element 0; an unaligned store writes the vector's
32 bytes in order, least significant first. -/

/-- Whether two slices share an address: what `ptr::eq` decides of two equal
slices, which the translation does not model. -/
opaque low.x86_64.sha3_keccak4x_avx2.sameAddress :
  Slice (Array Std.U8 8#usize) → Slice (Array Std.U8 8#usize) → Bool

/-- `shared`: true only where the four slices are equal. -/
def low.x86_64.sha3_keccak4x_avx2.shared (l0 l1 l2 l3 : Slice (Array Std.U8 8#usize)) :
    Result Bool :=
  ok (decide (l1 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l1 l0 &&
    (decide (l2 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l2 l0) &&
    (decide (l3 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l3 l0))

/-- `row`: words `k` to `k + 3`, little-endian, word `k` in element 0. -/
def low.x86_64.sha3_keccak4x_avx2.row (words : Slice (Array Std.U8 8#usize)) (k : Std.Usize) :
    Result core.core_arch.x86.__m256i :=
  if k.val + 4 ≤ words.length then
    ok (rind.simd.ofLanes64x4 fun i => (core.num.I64.from_le_bytes words.val[k.val + i]!).bv)
  else fail .panic

/-- `store`: the vector's 32 bytes, least significant first. -/
def low.x86_64.sha3_keccak4x_avx2.store (out : Array Std.U8 32#usize) (v : core.core_arch.x86.__m256i) :
    Result (Array Std.U8 32#usize) :=
  ok (Array.make 32#usize ((List.range 32).map fun i => (⟨v.extractLsb' (8 * i) 8⟩ : Std.U8))
    (by simp))

/-! SLH-DSA's multi-lane hashing: the eight-way SHA-256 entry point and the
multi-way SHAKE256 glue, whose lane borrows and function-pointer dispatch
Aeneas cannot translate. `Rind.X86_64.SlhDsaGlue` models both, quoting their
Rust, and its theorems take them to be those models (`SlhDsaGlue.Glue`). -/

/-- Whether SLH-DSA's SHAKE256 hashes eight lanes at once, a check of the
CPU that reads no input, modelled by hand, since the translation leaves
`crate::low` opaque. `admin/prove` fails unless this quote is still that
Rust:

```rust
pub(crate) fn sha3_keccak8x_available() -> bool {
    #[cfg(rind_backend = "x86_64")]
    return super::super::x86_64::cpu::HaveAvx512Vl::check().is_some();
    #[cfg(not(rind_backend = "x86_64"))]
    false
}

```
-/
def low.generic.keccak4x.sha3_keccak8x_available : Result Bool := do
  let vl ← low.x86_64.cpu.HaveAvx512Vl.check
  ok vl.isSome

opaque low.x86_64.sha256x8.sha256_finish_x8 :
  Array Std.U32 8#usize → Slice (Slice Std.U8) → Array Std.U8 8#usize →
    Result (Array (Array Std.U8 32#usize) 8#usize)

opaque mid.sha3.shake256_xn {OUT : Std.Usize} {P : Std.Usize} :
  Slice (Array (Slice Std.U8) P) → Slice (Array Std.U8 OUT) →
    Result (Slice (Array Std.U8 OUT))

end rind.x86_64
