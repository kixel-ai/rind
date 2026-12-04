module
public import Rind.X86_64.Simd
public import Rind.HashSpec
@[expose] public section

/-!
# The x86_64 eight-way AVX2 SHA-256 block function

Aeneas stops in the loop that writes the transposed rows. This hand model
uses the same AVX2 intrinsics on registers containing the loaded bytes and
words. `admin/prove` checks the quote against the Rust.

```rust
fn compress(states: &mut [[u32; 8]; 8], blocks: &[[u8; 64]; 8]) {
    let bswap = _mm256_set_epi8(
        12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11, 4, 5,
        6, 7, 0, 1, 2, 3,
    );

    let mut init = [_mm256_setzero_si256(); 8];
    let mut w = [_mm256_setzero_si256(); 16];
    for j in 0..8 {
        // SAFETY: each state is 32 readable bytes, and each block 64.
        unsafe {
            init[j] = _mm256_loadu_si256(states[j].as_ptr().cast());
            w[j] = _mm256_shuffle_epi8(_mm256_loadu_si256(blocks[j].as_ptr().cast()), bswap);
            w[j + 8] =
                _mm256_shuffle_epi8(_mm256_loadu_si256(blocks[j][32..].as_ptr().cast()), bswap);
        }
    }
    // Lane `j` of word `i` is block `j`'s word `i`, and likewise the state.
    transpose(&mut init);
    let (low, high) = w.split_at_mut(8);
    transpose(low.try_into().unwrap());
    transpose(high.try_into().unwrap());

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = init;

    macro_rules! round {
        ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident, $i:expr) => {
            let i = $i;
            if i >= 16 {
                w[i & 15] = add(
                    add(small_sigma1(w[(i - 2) & 15]), w[(i - 7) & 15]),
                    add(small_sigma0(w[(i - 15) & 15]), w[i & 15]),
                );
            }
            let t0 = add(
                add(add($h, big_sigma1($e)), ch($e, $f, $g)),
                add(_mm256_set1_epi32(K[i] as i32), w[i & 15]),
            );
            $d = add($d, t0);
            $h = add(t0, add(big_sigma0($a), maj($a, $b, $c)));
        };
    }

    for i in (0..64).step_by(8) {
        round!(a, b, c, d, e, f, g, h, i);
        round!(h, a, b, c, d, e, f, g, i + 1);
        round!(g, h, a, b, c, d, e, f, i + 2);
        round!(f, g, h, a, b, c, d, e, i + 3);
        round!(e, f, g, h, a, b, c, d, i + 4);
        round!(d, e, f, g, h, a, b, c, i + 5);
        round!(c, d, e, f, g, h, a, b, i + 6);
        round!(b, c, d, e, f, g, h, a, i + 7);
    }

    let mut out = [a, b, c, d, e, f, g, h];
    for (out, init) in out.iter_mut().zip(init) {
        *out = add(*out, init);
    }
    transpose(&mut out);
    for j in 0..8 {
        // SAFETY: each state is 32 writable bytes.
        unsafe { _mm256_storeu_si256(states[j].as_mut_ptr().cast(), out[j]) };
    }
}

fn transpose(s: &mut [__m256i; 8]) {
    let t0 = [
        _mm256_unpacklo_epi32(s[0], s[1]),
        _mm256_unpackhi_epi32(s[0], s[1]),
        _mm256_unpacklo_epi32(s[2], s[3]),
        _mm256_unpackhi_epi32(s[2], s[3]),
        _mm256_unpacklo_epi32(s[4], s[5]),
        _mm256_unpackhi_epi32(s[4], s[5]),
        _mm256_unpacklo_epi32(s[6], s[7]),
        _mm256_unpackhi_epi32(s[6], s[7]),
    ];
    let t1 = [
        _mm256_unpacklo_epi64(t0[0], t0[2]),
        _mm256_unpackhi_epi64(t0[0], t0[2]),
        _mm256_unpacklo_epi64(t0[1], t0[3]),
        _mm256_unpackhi_epi64(t0[1], t0[3]),
        _mm256_unpacklo_epi64(t0[4], t0[6]),
        _mm256_unpackhi_epi64(t0[4], t0[6]),
        _mm256_unpacklo_epi64(t0[5], t0[7]),
        _mm256_unpackhi_epi64(t0[5], t0[7]),
    ];
    for i in 0..4 {
        s[i] = _mm256_permute2x128_si256::<0x20>(t1[i], t1[i + 4]);
        s[i + 4] = _mm256_permute2x128_si256::<0x31>(t1[i], t1[i + 4]);
    }
}

fn add(a: __m256i, b: __m256i) -> __m256i {
    _mm256_add_epi32(a, b)
}

fn rotr<const R: i32, const L: i32>(x: __m256i) -> __m256i {
    _mm256_or_si256(_mm256_srli_epi32::<R>(x), _mm256_slli_epi32::<L>(x))
}

fn big_sigma0(x: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(rotr::<2, 30>(x), rotr::<13, 19>(x)),
        rotr::<22, 10>(x),
    )
}

fn big_sigma1(x: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(rotr::<6, 26>(x), rotr::<11, 21>(x)),
        rotr::<25, 7>(x),
    )
}

fn small_sigma0(x: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(rotr::<7, 25>(x), rotr::<18, 14>(x)),
        _mm256_srli_epi32::<3>(x),
    )
}

fn small_sigma1(x: __m256i) -> __m256i {
    _mm256_xor_si256(
        _mm256_xor_si256(rotr::<17, 15>(x), rotr::<19, 13>(x)),
        _mm256_srli_epi32::<10>(x),
    )
}

fn ch(e: __m256i, f: __m256i, g: __m256i) -> __m256i {
    _mm256_xor_si256(_mm256_and_si256(e, f), _mm256_andnot_si256(e, g))
}

fn maj(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
    _mm256_or_si256(
        _mm256_and_si256(a, b),
        _mm256_and_si256(c, _mm256_or_si256(a, b)),
    )
}

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

```

The transposes each use the eight input registers for every output.
The round macro advances the schedule only after the first sixteen rounds.
Its calls rotate the Rust variable names, so the model rotates their logical
positions after each call. Eight calls return the names to their original
positions. All lengths, indices and loop bounds are public and fixed.
-/

namespace rind.x86_64.sha256x8_model

open Aeneas Aeneas.Std Result rind.simd rind.vale
open core.core_arch.x86.avx core.core_arch.x86.avx2

def constants : List (BitVec 32) :=
  [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

theorem constants_spec : constants = rind.spec.sha256.K := rfl

/-- Sixteen bytes, starting at `offset`, as read by an unaligned load. -/
def loadHalf (b : List Byte) (offset : Nat) : BitVec 128 :=
  leBytesToQuad32 ((b.drop offset).take 16)

/-- The two adjacent 128-bit halves read by an unaligned load. -/
def loadBytes256 (b : List Byte) (offset : Nat) : BitVec 256 :=
  loadHalf b (offset + 16) ++ loadHalf b offset

/-- The byte shuffle mask used before transposing the words of each block. -/
def swapMask : Result (BitVec 256) :=
  _mm256_set_epi8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 10#i8 11#i8
    4#i8 5#i8 6#i8 7#i8 0#i8 1#i8 2#i8 3#i8
    12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 10#i8 11#i8
    4#i8 5#i8 6#i8 7#i8 0#i8 1#i8 2#i8 3#i8

/-- The two unpack stages, followed by the cross-half permutations. -/
def transpose (s : List (BitVec 256)) : Result (List (BitVec 256)) := do
  let a₀ ← _mm256_unpacklo_epi32 s[0]! s[1]!
  let a₁ ← _mm256_unpackhi_epi32 s[0]! s[1]!
  let a₂ ← _mm256_unpacklo_epi32 s[2]! s[3]!
  let a₃ ← _mm256_unpackhi_epi32 s[2]! s[3]!
  let a₄ ← _mm256_unpacklo_epi32 s[4]! s[5]!
  let a₅ ← _mm256_unpackhi_epi32 s[4]! s[5]!
  let a₆ ← _mm256_unpacklo_epi32 s[6]! s[7]!
  let a₇ ← _mm256_unpackhi_epi32 s[6]! s[7]!
  let b₀ ← _mm256_unpacklo_epi64 a₀ a₂
  let b₁ ← _mm256_unpackhi_epi64 a₀ a₂
  let b₂ ← _mm256_unpacklo_epi64 a₁ a₃
  let b₃ ← _mm256_unpackhi_epi64 a₁ a₃
  let b₄ ← _mm256_unpacklo_epi64 a₄ a₆
  let b₅ ← _mm256_unpackhi_epi64 a₄ a₆
  let b₆ ← _mm256_unpacklo_epi64 a₅ a₇
  let b₇ ← _mm256_unpackhi_epi64 a₅ a₇
  let t₀ ← _mm256_permute2x128_si256 0x20#i32 b₀ b₄
  let t₁ ← _mm256_permute2x128_si256 0x20#i32 b₁ b₅
  let t₂ ← _mm256_permute2x128_si256 0x20#i32 b₂ b₆
  let t₃ ← _mm256_permute2x128_si256 0x20#i32 b₃ b₇
  let t₄ ← _mm256_permute2x128_si256 0x31#i32 b₀ b₄
  let t₅ ← _mm256_permute2x128_si256 0x31#i32 b₁ b₅
  let t₆ ← _mm256_permute2x128_si256 0x31#i32 b₂ b₆
  let t₇ ← _mm256_permute2x128_si256 0x31#i32 b₃ b₇
  ok [t₀, t₁, t₂, t₃, t₄, t₅, t₆, t₇]

def rotr (r l : Std.I32) (x : BitVec 256) : Result (BitVec 256) := do
  let lo ← _mm256_srli_epi32 r x
  let hi ← _mm256_slli_epi32 l x
  _mm256_or_si256 lo hi

def xor3 (a b c : BitVec 256) : Result (BitVec 256) := do
  let ab ← _mm256_xor_si256 a b
  _mm256_xor_si256 ab c

def bigSigma0 (x : BitVec 256) : Result (BitVec 256) := do
  let a ← rotr 2#i32 30#i32 x
  let b ← rotr 13#i32 19#i32 x
  let c ← rotr 22#i32 10#i32 x
  xor3 a b c

def bigSigma1 (x : BitVec 256) : Result (BitVec 256) := do
  let a ← rotr 6#i32 26#i32 x
  let b ← rotr 11#i32 21#i32 x
  let c ← rotr 25#i32 7#i32 x
  xor3 a b c

def smallSigma0 (x : BitVec 256) : Result (BitVec 256) := do
  let a ← rotr 7#i32 25#i32 x
  let b ← rotr 18#i32 14#i32 x
  let c ← _mm256_srli_epi32 3#i32 x
  xor3 a b c

def smallSigma1 (x : BitVec 256) : Result (BitVec 256) := do
  let a ← rotr 17#i32 15#i32 x
  let b ← rotr 19#i32 13#i32 x
  let c ← _mm256_srli_epi32 10#i32 x
  xor3 a b c

def choose (e f g : BitVec 256) : Result (BitVec 256) := do
  let ef ← _mm256_and_si256 e f
  let eg ← _mm256_andnot_si256 e g
  _mm256_xor_si256 ef eg

def majority (a b c : BitVec 256) : Result (BitVec 256) := do
  let ab ← _mm256_and_si256 a b
  let a_or_b ← _mm256_or_si256 a b
  let c' ← _mm256_and_si256 c a_or_b
  _mm256_or_si256 ab c'

/-- SIMD registers for the working state and circular schedule. -/
structure Work where
  regs : List (BitVec 256)
  msg : Nat → BitVec 256

/-- One schedule expansion, overwriting the oldest word once the input words are used. -/
def scheduleStep (m : Nat → BitVec 256) (i : Nat) : Result (Nat → BitVec 256) :=
  if i < 16 then ok m else do
    let sigma1 ← smallSigma1 (m ((i - 2) % 16))
    let x ← _mm256_add_epi32 sigma1 (m ((i - 7) % 16))
    let sigma0 ← smallSigma0 (m ((i - 15) % 16))
    let y ← _mm256_add_epi32 sigma0 (m (i % 16))
    let word ← _mm256_add_epi32 x y
    ok (fun j => if j = i % 16 then word else m j)

/-- The round macro, with the resulting working words in logical SHA-256 order. -/
def step (s : Work) (i : Nat) : Result Work := do
  let w ← scheduleStep s.msg i
  let a := s.regs[0]!
  let b := s.regs[1]!
  let c := s.regs[2]!
  let d := s.regs[3]!
  let e := s.regs[4]!
  let f := s.regs[5]!
  let g := s.regs[6]!
  let h := s.regs[7]!
  let sigma1 ← bigSigma1 e
  let h1 ← _mm256_add_epi32 h sigma1
  let ch ← choose e f g
  let h2 ← _mm256_add_epi32 h1 ch
  let k ← _mm256_set1_epi32 ⟨constants[i]!⟩
  let kw ← _mm256_add_epi32 k (w (i % 16))
  let t ← _mm256_add_epi32 h2 kw
  let d' ← _mm256_add_epi32 d t
  let sigma0 ← bigSigma0 a
  let maj ← majority a b c
  let t2 ← _mm256_add_epi32 sigma0 maj
  let h' ← _mm256_add_epi32 t t2
  ok ⟨[h', a, b, c, d', e, f, g], w⟩

/-- Run one round group after another, beginning with round zero. -/
def rounds (s : Work) : Nat → Result Work
  | 0 => ok s
  | n+1 => do
    let r ← rounds s n
    step r n

/-- Each row after transposing back is one hash's eight updated chaining words. -/
def compress (s : Fin 8 → Fin 8 → BitVec 32) (b : Fin 8 → List Byte) :
    Result (List (List (BitVec 32))) := do
  let mask ← swapMask
  let init ← transpose ((List.finRange 8).map fun j => ofLanes32x8 fun k => s j ⟨k % 8, by omega⟩)
  let lo ← (List.finRange 8).mapM (fun j => _mm256_shuffle_epi8 (loadBytes256 (b j) 0) mask)
  let hi ← (List.finRange 8).mapM (fun j => _mm256_shuffle_epi8 (loadBytes256 (b j) 32) mask)
  let lo ← transpose lo
  let hi ← transpose hi
  let m := lo ++ hi
  let r ← rounds ⟨init, fun i => m[i]!⟩ 64
  let sums ← (List.zip r.regs init).mapM fun (a, b) => _mm256_add_epi32 a b
  let rows ← transpose sums
  ok (rows.map fun row => (List.range 8).map (lane32x8 row))

end rind.x86_64.sha256x8_model
