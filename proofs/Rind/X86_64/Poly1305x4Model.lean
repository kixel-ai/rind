module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Poly1305x4Ops.Funs
public import Rind.X86_64.Argon2Simd
@[expose] public section
set_option linter.style.nameCheck false

/-!
# The x86_64 four-way AVX2 Poly1305 driver

`low::x86_64::poly1305::run_avx2` loads and stores through raw pointers, which
Aeneas cannot translate, so this models it and its loads by hand over AVX2
registers, and calls the translated arithmetic, `mul_5x5`, `mac_5x5` and
`reduce_avx2`, in `Rind.Poly1305x4Ops.Funs`. `admin/prove` checks the Rust it
models against these quotes.

```rust
unsafe fn run_avx2(
    state: &mut [[u32; 4]; 5],
    r4: &[u32; 5],
    r8: &[u32; 5],
    chunks8: &[[u8; 128]],
    extra4: Option<&[u8; 64]>,
) {
    let _mcdt = crate::low::Mcdt::enter();

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn load_limb(src: &[u32; 4]) -> __m256i {
        // SAFETY: `src` is 16 readable bytes.
        let v = unsafe { _mm_loadu_si128(src.as_ptr().cast()) };
        _mm256_permute4x64_epi64::<0xd8>(_mm256_cvtepu32_epi64(v))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn store_limb(dst: &mut [u32; 4], v: __m256i) {
        let s = _mm256_shuffle_epi32::<0xd8>(v);
        let lo = _mm256_castsi256_si128(s);
        let hi = _mm256_extracti128_si256::<1>(s);
        let packed = _mm_unpacklo_epi32(lo, hi);
        // SAFETY: `dst` is 16 writable bytes.
        unsafe { _mm_storeu_si128(dst.as_mut_ptr().cast(), packed) };
    }

    let mut p = [
        // SAFETY: AVX2 enabled; each `state[i]` is 16 bytes.
        unsafe { load_limb(&state[0]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[1]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[2]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[3]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[4]) },
    ];

    let a = [
        _mm256_set1_epi64x(i64::from(r8[0])),
        _mm256_set1_epi64x(i64::from(r8[1])),
        _mm256_set1_epi64x(i64::from(r8[2])),
        _mm256_set1_epi64x(i64::from(r8[3])),
        _mm256_set1_epi64x(i64::from(r8[4])),
    ];
    let a5 = [
        _mm256_set1_epi64x(i64::from(r8[1].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[2].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[3].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[4].wrapping_mul(5))),
    ];
    let b = [
        _mm256_set1_epi64x(i64::from(r4[0])),
        _mm256_set1_epi64x(i64::from(r4[1])),
        _mm256_set1_epi64x(i64::from(r4[2])),
        _mm256_set1_epi64x(i64::from(r4[3])),
        _mm256_set1_epi64x(i64::from(r4[4])),
    ];
    let b5 = [
        _mm256_set1_epi64x(i64::from(r4[1].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[2].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[3].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[4].wrapping_mul(5))),
    ];
    let mask26 = _mm256_set1_epi64x(0x03ff_ffff);
    let hibit = _mm256_set1_epi64x(1 << 24);

    for chunk in chunks8 {
        // SAFETY: AVX2 enabled and `_mcdt` is held; `chunk` is 128 bytes.
        p = unsafe { step_8blocks(p, chunk, &a, &a5, &b, &b5, mask26, hibit) };
    }
    if let Some(chunk4) = extra4 {
        // SAFETY: AVX2 enabled and `_mcdt` is held; `chunk4` is 64 bytes.
        p = unsafe { step_4blocks(p, chunk4, &b, &b5, mask26, hibit) };
    }

    // SAFETY: AVX2 enabled; each `state[i]` is 16 bytes.
    unsafe {
        store_limb(&mut state[0], p[0]);
        store_limb(&mut state[1], p[1]);
        store_limb(&mut state[2], p[2]);
        store_limb(&mut state[3], p[3]);
        store_limb(&mut state[4], p[4]);
    }
}

unsafe fn load_4blocks_avx2(ptr: *const u8, mask26: __m256i, hibit: __m256i) -> [__m256i; 5] {
    // SAFETY: caller guarantees 64 readable bytes at `ptr`.
    let v0 = unsafe { _mm256_loadu_si256(ptr.cast()) };
    // SAFETY: caller guarantees 64 readable bytes at `ptr`.
    let v1 = unsafe { _mm256_loadu_si256(ptr.add(32).cast()) };

    let lo = _mm256_unpacklo_epi64(v0, v1);
    let hi = _mm256_unpackhi_epi64(v0, v1);

    let m0 = _mm256_and_si256(lo, mask26);
    let m1 = _mm256_and_si256(_mm256_srli_epi64::<26>(lo), mask26);
    let m2 = _mm256_and_si256(
        _mm256_or_si256(_mm256_srli_epi64::<52>(lo), _mm256_slli_epi64::<12>(hi)),
        mask26,
    );
    let m3 = _mm256_and_si256(_mm256_srli_epi64::<14>(hi), mask26);
    let m4 = _mm256_or_si256(_mm256_srli_epi64::<40>(hi), hibit);
    [m0, m1, m2, m3, m4]
}

unsafe fn step_8blocks(
    p: [__m256i; 5],
    chunk: &[u8; 128],
    a: &[__m256i; 5],
    a5: &[__m256i; 4],
    b: &[__m256i; 5],
    b5: &[__m256i; 4],
    mask26: __m256i,
    hibit: __m256i,
) -> [__m256i; 5] {
    let d = mul_5x5(p, a, a5);
    // SAFETY: `chunk` has 128 bytes; `chunk.as_ptr()` has 64 readable bytes.
    let m1 = unsafe { load_4blocks_avx2(chunk.as_ptr(), mask26, hibit) };
    let d = mac_5x5(d, m1, b, b5);
    // SAFETY: `chunk` has 128 bytes; offset 64 has 64 readable bytes.
    let m2 = unsafe { load_4blocks_avx2(chunk.as_ptr().add(64), mask26, hibit) };
    let d = [
        _mm256_add_epi64(d[0], m2[0]),
        _mm256_add_epi64(d[1], m2[1]),
        _mm256_add_epi64(d[2], m2[2]),
        _mm256_add_epi64(d[3], m2[3]),
        _mm256_add_epi64(d[4], m2[4]),
    ];
    reduce_avx2(d, mask26)
}

unsafe fn step_4blocks(
    p: [__m256i; 5],
    chunk4: &[u8; 64],
    b: &[__m256i; 5],
    b5: &[__m256i; 4],
    mask26: __m256i,
    hibit: __m256i,
) -> [__m256i; 5] {
    let d = mul_5x5(p, b, b5);
    // SAFETY: `chunk4` has 64 readable bytes.
    let m = unsafe { load_4blocks_avx2(chunk4.as_ptr(), mask26, hibit) };
    let d = [
        _mm256_add_epi64(d[0], m[0]),
        _mm256_add_epi64(d[1], m[1]),
        _mm256_add_epi64(d[2], m[2]),
        _mm256_add_epi64(d[3], m[3]),
        _mm256_add_epi64(d[4], m[4]),
    ];
    reduce_avx2(d, mask26)
}

```

`_mcdt` only fences the routine against a timing leak of some Intel CPUs, so
no value here depends on it.
-/

open Aeneas Aeneas.Std Result rind.simd

/-- `_mm256_cvtepu32_epi64`, `VPMOVZXDQ`: each 32-bit lane zero-extended. -/
def core.core_arch.x86.avx2._mm256_cvtepu32_epi64 (a : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m256i :=
  ok (ofLanes64x4 fun i => (lane32 a i).setWidth 64)

/-- `_mm256_extracti128_si256::<IMM1>`, `VEXTRACTI128`: the half that bit 0 of
`IMM1` selects. -/
def core.core_arch.x86.avx2._mm256_extracti128_si256 (IMM1 : Std.I32) (a : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m128i :=
  ok (half a (IMM1.bv.toNat % 2))

/-- `_mm_unpacklo_epi32`, `PUNPCKLDQ`: interleave the low two words. -/
def core.core_arch.x86.sse2._mm_unpacklo_epi32 (a b : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i :=
  ok (lane32 b 1 ++ lane32 a 1 ++ lane32 b 0 ++ lane32 a 0)

namespace rind.x86_64.poly1305x4_model

open core.core_arch.x86.avx core.core_arch.x86.avx2 core.core_arch.x86.sse2
open rind.poly1305x4ops.low.x86_64.poly1305

/-- The type of `__m256i`. -/
abbrev V := core.core_arch.x86.__m256i

/-- `load_limb`: the four words, in the order `[0, 2, 1, 3]`. -/
def loadLimb (src : Std.Array U32 4#usize) : Result V := do
  let v ← _mm256_cvtepu32_epi64 (ofLanes32 fun i => (src.val[i]!).bv)
  _mm256_permute4x64_epi64 0xd8#i32 v

/-- `store_limb`: each lane's low word, back in order. -/
def storeLimb (v : V) : Result (Std.Array U32 4#usize) := do
  let s ← _mm256_shuffle_epi32 0xd8#i32 v
  let lo ← _mm256_castsi256_si128 s
  let hi ← _mm256_extracti128_si256 1#i32 s
  let packed ← _mm_unpacklo_epi32 lo hi
  ok (Std.Array.make 4#usize
    [⟨lane32 packed 0⟩, ⟨lane32 packed 1⟩, ⟨lane32 packed 2⟩, ⟨lane32 packed 3⟩])

/-- `_mm256_set1_epi64x(i64::from(x))`. -/
def splat (x : U32) : Result V := _mm256_set1_epi64x ⟨x.bv.setWidth 64⟩

/-- The limbs of a key power, one to a vector. -/
def key (k : Std.Array U32 5#usize) : Result (Std.Array V 5#usize) := do
  let k0 ← splat k.val[0]!
  let k1 ← splat k.val[1]!
  let k2 ← splat k.val[2]!
  let k3 ← splat k.val[3]!
  let k4 ← splat k.val[4]!
  ok (Std.Array.make 5#usize [k0, k1, k2, k3, k4])

/-- Limbs 1 to 4 of a key power times five. -/
def key5 (k : Std.Array U32 5#usize) : Result (Std.Array V 4#usize) := do
  let k1 ← splat (core.num.U32.wrapping_mul k.val[1]! 5#u32)
  let k2 ← splat (core.num.U32.wrapping_mul k.val[2]! 5#u32)
  let k3 ← splat (core.num.U32.wrapping_mul k.val[3]! 5#u32)
  let k4 ← splat (core.num.U32.wrapping_mul k.val[4]! 5#u32)
  ok (Std.Array.make 4#usize [k1, k2, k3, k4])

/-- `_mm256_loadu_si256` of the 32 bytes from `offset`. -/
def load256 (b : List U8) (offset : Nat) : V :=
  ofHalves fun j => loadBytes ((b.drop (offset + 16 * j)).take 16)

/-- `load_4blocks_avx2` of the 64 bytes from `offset`. -/
def load4 (b : List U8) (offset : Nat) (mask26 hibit : V) : Result (Std.Array V 5#usize) := do
  let v0 := load256 b offset
  let v1 := load256 b (offset + 32)
  let lo ← _mm256_unpacklo_epi64 v0 v1
  let hi ← _mm256_unpackhi_epi64 v0 v1
  let m0 ← _mm256_and_si256 lo mask26
  let x1 ← _mm256_srli_epi64 26#i32 lo
  let m1 ← _mm256_and_si256 x1 mask26
  let x2 ← _mm256_srli_epi64 52#i32 lo
  let y2 ← _mm256_slli_epi64 12#i32 hi
  let z2 ← _mm256_or_si256 x2 y2
  let m2 ← _mm256_and_si256 z2 mask26
  let x3 ← _mm256_srli_epi64 14#i32 hi
  let m3 ← _mm256_and_si256 x3 mask26
  let x4 ← _mm256_srli_epi64 40#i32 hi
  let m4 ← _mm256_or_si256 x4 hibit
  ok (Std.Array.make 5#usize [m0, m1, m2, m3, m4])

/-- The message's limbs added to the columns. -/
def addLimbs (d m : Std.Array V 5#usize) : Result (Std.Array V 5#usize) := do
  let d0 ← _mm256_add_epi64 d.val[0]! m.val[0]!
  let d1 ← _mm256_add_epi64 d.val[1]! m.val[1]!
  let d2 ← _mm256_add_epi64 d.val[2]! m.val[2]!
  let d3 ← _mm256_add_epi64 d.val[3]! m.val[3]!
  let d4 ← _mm256_add_epi64 d.val[4]! m.val[4]!
  ok (Std.Array.make 5#usize [d0, d1, d2, d3, d4])

/-- `step_8blocks`. -/
def step8 (a : Std.Array V 5#usize) (a5 : Std.Array V 4#usize) (b : Std.Array V 5#usize)
    (b5 : Std.Array V 4#usize) (mask26 hibit : V) (p : Std.Array V 5#usize)
    (chunk : Std.Array U8 128#usize) : Result (Std.Array V 5#usize) := do
  let d ← mul_5x5 p a a5
  let m1 ← load4 chunk.val 0 mask26 hibit
  let d ← mac_5x5 d m1 b b5
  let m2 ← load4 chunk.val 64 mask26 hibit
  let d ← addLimbs d m2
  reduce_avx2 d mask26

/-- `step_4blocks`. -/
def step4 (b : Std.Array V 5#usize) (b5 : Std.Array V 4#usize) (mask26 hibit : V)
    (p : Std.Array V 5#usize) (chunk : Std.Array U8 64#usize) : Result (Std.Array V 5#usize) := do
  let d ← mul_5x5 p b b5
  let m ← load4 chunk.val 0 mask26 hibit
  let d ← addLimbs d m
  reduce_avx2 d mask26

/-- `run_avx2`, with the lanes it writes back. -/
def run (state : Std.Array (Std.Array U32 4#usize) 5#usize) (r4 r8 : Std.Array U32 5#usize)
    (chunks8 : Slice (Std.Array U8 128#usize)) (extra4 : Option (Std.Array U8 64#usize)) :
    Result (Std.Array (Std.Array U32 4#usize) 5#usize) := do
  let p0 ← loadLimb state.val[0]!
  let p1 ← loadLimb state.val[1]!
  let p2 ← loadLimb state.val[2]!
  let p3 ← loadLimb state.val[3]!
  let p4 ← loadLimb state.val[4]!
  let a ← key r8
  let a5 ← key5 r8
  let b ← key r4
  let b5 ← key5 r4
  let mask26 ← _mm256_set1_epi64x 0x3ffffff#i64
  let hibit ← _mm256_set1_epi64x 0x1000000#i64
  let p ← chunks8.val.foldlM (step8 a a5 b b5 mask26 hibit) (Std.Array.make 5#usize [p0, p1, p2, p3, p4])
  let p ← match extra4 with
    | none => ok p
    | some chunk4 => step4 b b5 mask26 hibit p chunk4
  let s0 ← storeLimb p.val[0]!
  let s1 ← storeLimb p.val[1]!
  let s2 ← storeLimb p.val[2]!
  let s3 ← storeLimb p.val[3]!
  let s4 ← storeLimb p.val[4]!
  ok (Std.Array.make 5#usize [s0, s1, s2, s3, s4])

end rind.x86_64.poly1305x4_model
