module
public import Aeneas
public import Rind.X86_64.AesOps.AssemblyExternal
public import Rind.X86_64.Simd
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# rind's 512-bit GHASH, and the SSSE3 routine's call

The 512-bit loop reads the powers and the blocks through raw pointers and
`transmute`s its constants, which Aeneas cannot translate, so the translation
leaves it opaque and this file models it over `Rind.X86_64.Simd`'s intrinsics,
beside the two small functions the rest of GHASH calls. `admin/prove` fails
unless these quotes are still that Rust, so a change to it is a change to this
model:

```rust
fn store_vector(block: __m128i) -> [u8; 16] {
    let mut out = [0; 16];
    // SAFETY: SSE2 is baseline and the array contains 16 writable bytes.
    unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), block) };
    out
}

impl GhashTableAvx512 {
    pub(crate) fn new(h: u128, token: HaveAvx512ForAesGcm) -> Self {
        let vaes = VaesKernel::avx512(h, token);
        let zen5 = token.is_zen5();
        let vg = zen5.then_some(LazyVgKey::with(token.vg_anywhere()));
        Self {
            vaes,
            vg,
            zen5,
            token,
        }
    }

    /// H^16, H^15, ... H^1: descending, so a tail of `n` blocks multiplies
    /// by the last `n`.
    fn powers(&self) -> &[__m512i; 4] {
        // SAFETY: 16 `__m128i` are four `__m512i`, the table is 64-byte
        // aligned as `__m512i` needs, and any bits are a valid `__m512i`.
        unsafe { &*core::ptr::from_ref(self.vaes.powers()).cast() }
    }

    /// Folds groups of 16 blocks into the state `xi`, in GCM's byte order.
    #[target_feature(enable = "vpclmulqdq,avx512bw,avx512f,avx512vl")]
    fn by16(&self, xi: &mut [u8; 16], groups: &[[[u8; 16]; 16]]) {
        let bswap_mask = _mm512_broadcast_i32x4(BYTESWAP);
        let mut current = _mm_shuffle_epi8(load_stored(xi), BYTESWAP);

        for group in groups {
            let group = group.as_flattened();
            // SAFETY: `group` is 256 readable bytes
            let (m0123, m4567, m89ab, mcdef) = unsafe {
                (
                    _mm512_loadu_epi8(group.as_ptr().add(0).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(64).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(128).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(192).cast()),
                )
            };

            let m0123 = _mm512_shuffle_epi8(m0123, bswap_mask);
            let m4567 = _mm512_shuffle_epi8(m4567, bswap_mask);
            let m89ab = _mm512_shuffle_epi8(m89ab, bswap_mask);
            let mcdef = _mm512_shuffle_epi8(mcdef, bswap_mask);

            let c0___ = _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current);
            let m0123 = _mm512_xor_epi64(m0123, c0___);

            current = _mul16(self, m0123, m4567, m89ab, mcdef);
        }

        *xi = store(_mm_shuffle_epi8(current, BYTESWAP));
    }
}

pub(crate) fn _mul16(
    table: &GhashTableAvx512,
    x0123: __m512i,
    x4567: __m512i,
    x89ab: __m512i,
    xcdef: __m512i,
) -> __m128i {
    let powers = table.powers();
    let gfpoly = _mm512_broadcast_i32x4(GF128_POLY_LO);

    let lo0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x00);
    let lo1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x00);
    let lo2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x00);

    let lo01 = _mm512_xor_epi32(lo0, lo1);
    let lo3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x00);
    let lo = _mm512_ternarylogic_epi64(lo2, lo3, lo01, TERNARY_XOR);
    let mi0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x01);

    let mi1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x01);
    let mi2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x01);
    let mi012 = _mm512_ternarylogic_epi32(mi0, mi1, mi2, TERNARY_XOR);
    let mi3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x01);

    let mi4 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x10);
    let mi01234 = _mm512_ternarylogic_epi32(mi012, mi3, mi4, TERNARY_XOR);
    let mi5 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x10);
    let mi6 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x10);

    let mi = _mm512_ternarylogic_epi64(mi01234, mi5, mi6, TERNARY_XOR);
    let lo_r = _mm512_clmulepi64_epi128(gfpoly, lo, 0x01);
    let mi7 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x10);
    let mi = _mm512_xor_epi32(mi7, mi);

    let lo_s = _mm512_shuffle_epi32(lo, 0b01_00_11_10);
    let hi0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x11);
    let hi1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x11);
    let hi2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x11);

    let mi = _mm512_ternarylogic_epi32(lo_r, lo_s, mi, TERNARY_XOR);
    let hi3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x11);
    let hi012 = _mm512_ternarylogic_epi32(hi0, hi1, hi2, TERNARY_XOR);
    let mi_r = _mm512_clmulepi64_epi128(gfpoly, mi, 0x01);

    let hi = _mm512_xor_epi32(hi012, hi3);
    let mi_s = _mm512_shuffle_epi32(mi, 0b01_00_11_10);
    let r = _mm512_ternarylogic_epi32(mi_r, mi_s, hi, TERNARY_XOR);

    // xor together all terms of `r`
    let a = _mm512_extracti32x4_epi32::<0>(r);
    let b = _mm512_extracti32x4_epi32::<1>(r);
    let c = _mm512_extracti32x4_epi32::<2>(r);
    let d = _mm512_extracti32x4_epi32::<3>(r);
    let ab = _mm_xor_si128(a, b);
    _mm_ternarylogic_epi32(ab, c, d, TERNARY_XOR)
}

pub(crate) fn _mul_tail(
    table: &GhashTableAvx512,
    current: __m128i,
    x: [__m512i; 4],
    len: usize,
) -> __m128i {
    // `x` holds at most 16 blocks, and the table 16 powers.
    assert!(len <= 256);
    let n = len.div_ceil(16);
    if n == 0 {
        return current;
    }

    // The powers descend to H^1, so H^n is `n` blocks before their end.
    let powers = table.vaes.powers();
    let (mut lo, mut mi, mut hi) = (
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
    );
    for (j, x) in x.into_iter().enumerate().take(n.div_ceil(4)) {
        let x = match j {
            0 => _mm512_xor_epi64(x, _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current)),
            _ => x,
        };
        // Up to four blocks left from here on, from H^(n-4j); slicing them
        // bounds the load by the table, whatever the arithmetic.
        let h = &powers[16 - n + 4 * j..][..(n - 4 * j).min(4)];
        // Two quadwords per block.
        let mask = u8::MAX >> (8 - 2 * h.len());
        // SAFETY: the mask covers `h`; masked-off lanes are not read.
        let h = unsafe { _mm512_maskz_loadu_epi64(mask, h.as_ptr().cast()) };
        lo = _mm512_xor_epi32(lo, _mm512_clmulepi64_epi128(x, h, 0x00));
        mi = _mm512_ternarylogic_epi32(
            mi,
            _mm512_clmulepi64_epi128(x, h, 0x01),
            _mm512_clmulepi64_epi128(x, h, 0x10),
            TERNARY_XOR,
        );
        hi = _mm512_xor_epi32(hi, _mm512_clmulepi64_epi128(x, h, 0x11));
    }

    let gfpoly = _mm512_broadcast_i32x4(GF128_POLY_LO);
    let lo_r = _mm512_clmulepi64_epi128(gfpoly, lo, 0x01);
    let lo_s = _mm512_shuffle_epi32(lo, 0b01_00_11_10);
    let mi = _mm512_ternarylogic_epi32(lo_r, lo_s, mi, TERNARY_XOR);
    let mi_r = _mm512_clmulepi64_epi128(gfpoly, mi, 0x01);
    let mi_s = _mm512_shuffle_epi32(mi, 0b01_00_11_10);
    let r = _mm512_ternarylogic_epi32(mi_r, mi_s, hi, TERNARY_XOR);

    // xor together all terms of `r`
    let a = _mm512_extracti32x4_epi32::<0>(r);
    let b = _mm512_extracti32x4_epi32::<1>(r);
    let c = _mm512_extracti32x4_epi32::<2>(r);
    let d = _mm512_extracti32x4_epi32::<3>(r);
    let ab = _mm_xor_si128(a, b);
    _mm_ternarylogic_epi32(ab, c, d, TERNARY_XOR)
}

const TERNARY_XOR: i32 = 0x96;

const BYTESWAP: __m128i = unsafe { mem::transmute(0x00010203_04050607_08090a0b_0c0d0e0fu128) };

const GF128_POLY_LO: __m128i =
    unsafe { mem::transmute([0xc2000000_00000000_00000000_00000000u128]) };

    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc's loop runs at least once.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple
        // of 16, and `self` an aligned table. The routine needs only SSSE3,
        // and only a `HaveSsse3` token builds `self`.
        unsafe {
            asm_call!(unsafe extern "sysv64" gcm_ghash_ssse3(xi, self, input.as_ptr().cast(), size_of_val(input)))
        }
    }

```

The model departs from the Rust in these ways, and adds no axiom:

- `load_stored` and `store` of 16 bytes keep them in order, the first lowest:
  `Rind.Lanes`'s `loadBytes` and `storeBytes`.
- A load of 64 bytes, `_mm512_loadu_epi8`, is the vector of the four 16-byte
  loads in its lanes, lane 0 first (`loadBytes512`), and
  `_mm512_maskz_loadu_epi64` under a mask of `h`'s quadwords loads `h`'s blocks
  into the low lanes and zeros above them. A `&[__m512i; 4]` cast from 16 byte
  arrays holds four blocks per vector, the first in lane 0.
- `by16`'s loop over its groups is a recursion over their bytes.
- `asm_call!` is the opaque `gcm_ghash_ssse3`, which takes the byte count as
  its register holds it.
-/

namespace rind.x86_64

open rind.vale rind.simd

/-- One full-width store. -/
def low.x86_64.ghash.store_vector (block : core.core_arch.x86.__m128i) : Result (Std.Array U8 16#usize) :=
  ok (storeBytes block)

/-- `ghash::BYTESWAP`. -/
def low.x86_64.ghash.BYTESWAP : Result core.core_arch.x86.__m128i :=
  ok 0x00010203_04050607_08090a0b_0c0d0e0f#128

/-- The sixteen blocks of a VAES kernel's table. -/
def low.x86_64.aes_gcm_vaes.VaesKernel.decodedPowers (self : low.x86_64.aes_gcm_vaes.VaesKernel) :
    Result (Std.Array (BitVec 128) 16#usize) :=
  ok (Std.Array.make 16#usize (self.htable.val.map (fun b => loadBytes b)) (by simp))

/-- 64 bytes as a 512-bit load reads them: the 16-byte loads of each lane's,
lane 0 first. -/
def loadBytes512 (bytes : List U8) : BitVec 512 :=
  ofLanes128 fun j => loadBytes ((bytes.drop (16 * j)).take 16)

/-- A 512-bit vector's bytes, as `_mm512_storeu_si512` writes them. -/
def bytes512 (v : BitVec 512) : List U8 :=
  (List.range 4).flatMap fun j => (storeBytes (lane128 v j)).val

def low.x86_64.ghash.GhashTableAvx512.powers (self : low.x86_64.ghash.GhashTableAvx512) :
    Result (List core.core_arch.x86.__m512i) := do
  let p ← low.x86_64.aes_gcm_vaes.VaesKernel.decodedPowers self.vaes
  ok ((List.range 4).map fun i => ofLanes128 fun j => p.val[4 * i + j]!)

/-- `ghash::TERNARY_XOR`. -/
def low.x86_64.ghash.ternaryXor : Std.I32 := 150#i32

/-- `ghash::GF128_POLY_LO`. -/
def low.x86_64.ghash.polyLo : core.core_arch.x86.__m128i := 0xc2000000_00000000_00000000_00000000#128

/-- `ghash::_mm512_extracti32x4_epi32` of each lane, XORed: the four lanes'
sum. -/
def low.x86_64.ghash.sumLanes (r : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m128i := do
  let a ← core.core_arch.x86.avx512f._mm512_extracti32x4_epi32 0#i32 r
  let b ← core.core_arch.x86.avx512f._mm512_extracti32x4_epi32 1#i32 r
  let c ← core.core_arch.x86.avx512f._mm512_extracti32x4_epi32 2#i32 r
  let d ← core.core_arch.x86.avx512f._mm512_extracti32x4_epi32 3#i32 r
  let ab ← core.core_arch.x86.sse2._mm_xor_si128 a b
  core.core_arch.x86.avx512f._mm_ternarylogic_epi32 low.x86_64.ghash.ternaryXor ab c d

/-- `_mul16`. -/
def low.x86_64.ghash._mul16 (table : low.x86_64.ghash.GhashTableAvx512)
    (x0123 x4567 x89ab xcdef : core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m128i := do
  let powers ← low.x86_64.ghash.GhashTableAvx512.powers table
  let p0 := powers[0]!
  let p1 := powers[1]!
  let p2 := powers[2]!
  let p3 := powers[3]!
  let gfpoly ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 low.x86_64.ghash.polyLo
  let tx := low.x86_64.ghash.ternaryXor
  let lo0 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 0#i32 x0123 p0
  let lo1 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 0#i32 x4567 p1
  let lo2 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 0#i32 x89ab p2
  let lo01 ← core.core_arch.x86.avx512f._mm512_xor_epi32 lo0 lo1
  let lo3 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 0#i32 xcdef p3
  let lo ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi64 tx lo2 lo3 lo01
  let mi0 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 x0123 p0
  let mi1 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 x4567 p1
  let mi2 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 x89ab p2
  let mi012 ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx mi0 mi1 mi2
  let mi3 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 xcdef p3
  let mi4 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 16#i32 x0123 p0
  let mi01234 ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx mi012 mi3 mi4
  let mi5 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 16#i32 x4567 p1
  let mi6 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 16#i32 x89ab p2
  let mi ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi64 tx mi01234 mi5 mi6
  let lo_r ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 gfpoly lo
  let mi7 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 16#i32 xcdef p3
  let mi ← core.core_arch.x86.avx512f._mm512_xor_epi32 mi7 mi
  let lo_s ← core.core_arch.x86.avx512f._mm512_shuffle_epi32 78#i32 lo
  let hi0 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 17#i32 x0123 p0
  let hi1 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 17#i32 x4567 p1
  let hi2 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 17#i32 x89ab p2
  let mi ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx lo_r lo_s mi
  let hi3 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 17#i32 xcdef p3
  let hi012 ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx hi0 hi1 hi2
  let mi_r ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 gfpoly mi
  let hi ← core.core_arch.x86.avx512f._mm512_xor_epi32 hi012 hi3
  let mi_s ← core.core_arch.x86.avx512f._mm512_shuffle_epi32 78#i32 mi
  let r ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx mi_r mi_s hi
  low.x86_64.ghash.sumLanes r

/-- `_mul_tail`'s loop over the vectors of blocks `j` on: each times its
powers, `powers`' blocks from `16 - n + 4j`, XORed into `lo`, `mi`, and `hi`,
`current` into the first. -/
def low.x86_64.ghash.mul_tail_loop (powers : List core.core_arch.x86.__m128i) (n : Nat)
    (current : core.core_arch.x86.__m128i) :
    Nat → List core.core_arch.x86.__m512i →
    core.core_arch.x86.__m512i × core.core_arch.x86.__m512i × core.core_arch.x86.__m512i →
    Result (core.core_arch.x86.__m512i × core.core_arch.x86.__m512i × core.core_arch.x86.__m512i)
  | _, [], acc => ok acc
  | j, x :: xs, (lo, mi, hi) => do
    let x ← if j = 0 then do
        let z ← core.core_arch.x86.avx512f._mm512_setzero_si512
        let c ← core.core_arch.x86.avx512f._mm512_inserti32x4 0#i32 z current
        core.core_arch.x86.avx512f._mm512_xor_epi64 x c
      else ok x
    let start := 16 - n + 4 * j
    if start > powers.length then fail .panic else
    let rest := powers.drop start
    let k := min (n - 4 * j) 4
    if k > rest.length then fail .panic else
    let h := ofLanes128 fun i => if i < k then rest[i]! else 0
    let t ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 0#i32 x h
    let lo ← core.core_arch.x86.avx512f._mm512_xor_epi32 lo t
    let t1 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 x h
    let t2 ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 16#i32 x h
    let mi ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 low.x86_64.ghash.ternaryXor mi t1 t2
    let t ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 17#i32 x h
    let hi ← core.core_arch.x86.avx512f._mm512_xor_epi32 hi t
    low.x86_64.ghash.mul_tail_loop powers n current (j + 1) xs (lo, mi, hi)

/-- `_mul_tail`. -/
def low.x86_64.ghash._mul_tail (table : low.x86_64.ghash.GhashTableAvx512)
    (current : core.core_arch.x86.__m128i) (x : List core.core_arch.x86.__m512i) (len : Nat) :
    Result core.core_arch.x86.__m128i := do
  if len > 256 then fail .panic else
  let n := (len + 15) / 16
  if n = 0 then ok current else
  let powers ← low.x86_64.aes_gcm_vaes.VaesKernel.decodedPowers table.vaes
  let z ← core.core_arch.x86.avx512f._mm512_setzero_si512
  let (lo, mi, hi) ← low.x86_64.ghash.mul_tail_loop powers.val n current 0 (x.take ((n + 3) / 4)) (z, z, z)
  let gfpoly ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 low.x86_64.ghash.polyLo
  let tx := low.x86_64.ghash.ternaryXor
  let lo_r ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 gfpoly lo
  let lo_s ← core.core_arch.x86.avx512f._mm512_shuffle_epi32 78#i32 lo
  let mi ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx lo_r lo_s mi
  let mi_r ← core.core_arch.x86.vpclmulqdq._mm512_clmulepi64_epi128 1#i32 gfpoly mi
  let mi_s ← core.core_arch.x86.avx512f._mm512_shuffle_epi32 78#i32 mi
  let r ← core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 tx mi_r mi_s hi
  low.x86_64.ghash.sumLanes r

/-- Four byte-reversed vectors of blocks, `current` XORed into the first
block, multiplied by `_mul16`. -/
def low.x86_64.ghash.hash16 (table : low.x86_64.ghash.GhashTableAvx512)
    (mask : core.core_arch.x86.__m512i) (m : List core.core_arch.x86.__m512i)
    (current : core.core_arch.x86.__m128i) : Result core.core_arch.x86.__m128i := do
  let m0 ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 m[0]! mask
  let m1 ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 m[1]! mask
  let m2 ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 m[2]! mask
  let m3 ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 m[3]! mask
  let z ← core.core_arch.x86.avx512f._mm512_setzero_si512
  let c ← core.core_arch.x86.avx512f._mm512_inserti32x4 0#i32 z current
  let m0 ← core.core_arch.x86.avx512f._mm512_xor_epi64 m0 c
  low.x86_64.ghash._mul16 table m0 m1 m2 m3

/-- `by16`'s loop over the groups' bytes. -/
def low.x86_64.ghash.GhashTableAvx512.by16_loop (self : low.x86_64.ghash.GhashTableAvx512)
    (mask : core.core_arch.x86.__m512i) :
    List (List U8) → core.core_arch.x86.__m128i → Result core.core_arch.x86.__m128i
  | [], current => ok current
  | group :: groups, current => do
    let current ← low.x86_64.ghash.hash16 self mask ((chunksOf 64 group).map loadBytes512) current
    low.x86_64.ghash.GhashTableAvx512.by16_loop self mask groups current

/-- `GhashTableAvx512::by16`, the 512-bit GHASH. -/
def low.x86_64.ghash.GhashTableAvx512.by16 (self : low.x86_64.ghash.GhashTableAvx512)
    (xi : Std.Array U8 16#usize) (groups : Slice (Std.Array (Std.Array U8 16#usize) 16#usize)) :
    Result (Std.Array U8 16#usize) := do
  let s ← low.x86_64.ghash.BYTESWAP
  let mask ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 s
  let current ← core.core_arch.x86.ssse3._mm_shuffle_epi8 (loadBytes xi.val) s
  let current ← low.x86_64.ghash.GhashTableAvx512.by16_loop self mask
    (groups.val.map fun g => g.val.flatMap (·.val)) current
  let current ← core.core_arch.x86.ssse3._mm_shuffle_epi8 current s
  ok (storeBytes current)

/-- The assembly loop would read a block even at length zero. -/
def low.x86_64.ghash_ssse3_x86_64.Ssse3Table.ghash (t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table)
    (xi : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) : Result (Std.Array U8 16#usize) :=
  if blocks.val = [] then ok xi
  else low.x86_64.ghash_ssse3_x86_64.gcm_ghash_ssse3 xi t blocks (BitVec.ofNat 64 (16 * blocks.length))

end rind.x86_64
