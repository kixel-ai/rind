module
public import Rind.Poly1305Lanes
@[expose] public section

/-!
# Four-lane Poly1305

The intrinsics are modeled at the level of integer lanes. The multiply,
accumulate and carry bounds in `Poly1305Lanes` justify treating the
widening operations as exact. The two layouts differ only in the mapping
of message blocks to physical lanes. The Rust below includes the dispatch
wrappers, key packing, loads, stores and both reduction schedules.

```rust
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `x86_64`.
//!
//! One-shot separate-pass `Poly1305` (used only on CPUs without SSE4.1, which
//! also lack AVX2) stays on the Lean-proven scalar implementation in
//! `low::generic::poly1305`.
//!
//! [`Unbounded`], used by `aead::Sealer`, dispatches to a hybrid scalar +
//! 4-way 26-bit AVX2 kernel (`P <- P * r^8 + M1 * r^4 + M2` with an optional
//! final 4-block step `P <- P * r^4 + M`, inspired by RustCrypto's `poly1305`
//! AVX2 backend) when AVX2 is available. Calls under 1024 bytes delegate
//! directly to `low::generic::poly1305::Poly1305` with zero SIMD or Intel MCDT
//! overhead; longer calls hold [`crate::low::Mcdt`] around every `vpmuludq`.
//!
//! See `low::generic::poly1305_simd` for the exact reduction bounds and
//! correctness argument of the 4-way 26-bit representation.

use core::arch::x86_64::*;

use super::cpu::HaveAvx2;
pub(crate) use crate::low::generic::poly1305::Poly1305;
use crate::low::generic::poly1305_simd::State;

/// Poly1305 over any length, for a message sealed in pieces.
// All zeroes is the `Scalar` variant, discriminant 0, of an all-zero
// `Poly1305`, which `Zeroable` requires to be valid.
#[repr(u8)]
pub(crate) enum Unbounded {
    Scalar(Poly1305),
    Avx2(Avx2Poly1305),
}

impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        match HaveAvx2::check() {
            Some(token) => Self::Avx2(Avx2Poly1305::new(key, token)),
            None => Self::Scalar(Poly1305::new(key)),
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        match self {
            Self::Scalar(p) => p.add_bytes(bytes),
            Self::Avx2(p) => p.add_bytes(bytes),
        }
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        match self {
            Self::Scalar(p) => p.finish(),
            Self::Avx2(p) => p.finish(),
        }
    }
}

pub(crate) struct Avx2Poly1305 {
    state: State,
    token: HaveAvx2,
}

impl Avx2Poly1305 {
    fn new(key: &[u8; 32], token: HaveAvx2) -> Self {
        Self {
            state: State::new(key),
            token,
        }
    }

    #[inline]
    fn add_bytes(&mut self, bytes: &[u8]) {
        let token = self.token;
        self.state
            .add_bytes(bytes, |mut p, r4, r8, chunks8, extra4| {
                let _ = token;
                // SAFETY: `token` proves the `avx` and `avx2` CPU features.
                unsafe { run_avx2(&mut p, r4, r8, chunks8, extra4) };
                p
            });
    }

    fn finish(self) -> [u8; 16] {
        self.state.finish()
    }
}

/// Runs fused 8-block AVX2 steps `P <- P * r^8 + M1 * r^4 + M2` over `chunks8`,
/// followed by an optional 4-block step `P <- P * r^4 + M` on `extra4`.
///
/// Inside this function, lanes of `p0..p4` are kept in `[0, 2, 1, 3]` order so
/// `load_4blocks_avx2` needs only `vpunpck{l,h}qdq` and no cross-lane `vpermq`
/// inside the loop.
#[target_feature(enable = "avx2")]
#[inline(never)]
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

/// Loads 4 full 16-byte blocks (64 bytes) into five 26-bit limbs in `[0, 2, 1, 3]`
/// lane order with the `2^128` bit set.
#[inline]
#[target_feature(enable = "avx2")]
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

#[inline]
#[target_feature(enable = "avx2")]
fn mul_add(acc: __m256i, x: __m256i, y: __m256i) -> __m256i {
    _mm256_add_epi64(acc, _mm256_mul_epu32(x, y))
}

/// Schoolbook 5x5 product `x * k (mod 2^130 - 5)` into five 64-bit accumulators.
#[inline]
#[target_feature(enable = "avx2")]
fn mul_5x5(x: [__m256i; 5], k: &[__m256i; 5], k5: &[__m256i; 4]) -> [__m256i; 5] {
    let d0 = _mm256_mul_epu32(x[0], k[0]);
    let d1 = _mm256_mul_epu32(x[0], k[1]);
    let d2 = _mm256_mul_epu32(x[0], k[2]);
    let d3 = _mm256_mul_epu32(x[0], k[3]);
    let d4 = _mm256_mul_epu32(x[0], k[4]);
    mac_tail([d0, d1, d2, d3, d4], x, k, k5)
}

/// Accumulates `x * k (mod 2^130 - 5)` into `d`.
#[inline]
#[target_feature(enable = "avx2")]
fn mac_5x5(
    mut d: [__m256i; 5],
    x: [__m256i; 5],
    k: &[__m256i; 5],
    k5: &[__m256i; 4],
) -> [__m256i; 5] {
    d[0] = mul_add(d[0], x[0], k[0]);
    d[1] = mul_add(d[1], x[0], k[1]);
    d[2] = mul_add(d[2], x[0], k[2]);
    d[3] = mul_add(d[3], x[0], k[3]);
    d[4] = mul_add(d[4], x[0], k[4]);
    mac_tail(d, x, k, k5)
}

#[inline]
#[target_feature(enable = "avx2")]
fn mac_tail(
    mut d: [__m256i; 5],
    x: [__m256i; 5],
    k: &[__m256i; 5],
    k5: &[__m256i; 4],
) -> [__m256i; 5] {
    d[0] = mul_add(d[0], x[1], k5[3]);
    d[1] = mul_add(d[1], x[1], k[0]);
    d[2] = mul_add(d[2], x[1], k[1]);
    d[3] = mul_add(d[3], x[1], k[2]);
    d[4] = mul_add(d[4], x[1], k[3]);

    d[0] = mul_add(d[0], x[2], k5[2]);
    d[1] = mul_add(d[1], x[2], k5[3]);
    d[2] = mul_add(d[2], x[2], k[0]);
    d[3] = mul_add(d[3], x[2], k[1]);
    d[4] = mul_add(d[4], x[2], k[2]);

    d[0] = mul_add(d[0], x[3], k5[1]);
    d[1] = mul_add(d[1], x[3], k5[2]);
    d[2] = mul_add(d[2], x[3], k5[3]);
    d[3] = mul_add(d[3], x[3], k[0]);
    d[4] = mul_add(d[4], x[3], k[1]);

    d[0] = mul_add(d[0], x[4], k5[0]);
    d[1] = mul_add(d[1], x[4], k5[1]);
    d[2] = mul_add(d[2], x[4], k5[2]);
    d[3] = mul_add(d[3], x[4], k5[3]);
    d[4] = mul_add(d[4], x[4], k[0]);
    d
}

#[inline]
#[target_feature(enable = "avx2")]
fn reduce_avx2(d: [__m256i; 5], mask26: __m256i) -> [__m256i; 5] {
    let [d0, mut d1, mut d2, d3, mut d4] = d;

    // 1) d0 -> d1 and d3 -> d4
    let c0 = _mm256_srli_epi64::<26>(d0);
    let mut h0 = _mm256_and_si256(d0, mask26);
    d1 = _mm256_add_epi64(d1, c0);

    let c3 = _mm256_srli_epi64::<26>(d3);
    let mut h3 = _mm256_and_si256(d3, mask26);
    d4 = _mm256_add_epi64(d4, c3);

    // 2) d1 -> d2 and d4 -> h0 (*5)
    let c1 = _mm256_srli_epi64::<26>(d1);
    let mut h1 = _mm256_and_si256(d1, mask26);
    d2 = _mm256_add_epi64(d2, c1);

    let c4 = _mm256_srli_epi64::<26>(d4);
    let mut h4 = _mm256_and_si256(d4, mask26);
    h0 = _mm256_add_epi64(h0, _mm256_add_epi64(c4, _mm256_slli_epi64::<2>(c4)));

    // 3) d2 -> h3 and h0 -> h1
    let c2 = _mm256_srli_epi64::<26>(d2);
    let h2 = _mm256_and_si256(d2, mask26);
    h3 = _mm256_add_epi64(h3, c2);

    let c0b = _mm256_srli_epi64::<26>(h0);
    h0 = _mm256_and_si256(h0, mask26);
    h1 = _mm256_add_epi64(h1, c0b);

    // 4) h3 -> h4
    let c3b = _mm256_srli_epi64::<26>(h3);
    h3 = _mm256_and_si256(h3, mask26);
    h4 = _mm256_add_epi64(h4, c3b);

    [h0, h1, h2, h3, h4]
}

/// Fused 8-block step: `P <- reduce(P * r^8 + M1 * r^4 + M2)`.
#[inline]
#[target_feature(enable = "avx2")]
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

/// 4-block tail step: `P <- reduce(P * r^4 + M)`.
#[inline]
#[target_feature(enable = "avx2")]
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
-/
namespace rind.spec.poly1305.simd

/-- Physical index of each logical block, also the inverse permutation used
at the store. AVX2 unpacks within each 128-bit half. NEON uses vld4q. -/
inductive Layout where
  | avx2
  | neon

def Layout.index : Layout → Fin 4 → Fin 4
  | .avx2, 1 => 2
  | .avx2, 2 => 1
  | _, i => i

theorem Layout.inverse (o : Layout) : ∀ i, o.index (o.index i) = i := by
  cases o <;> decide

abbrev Group := Fin 4 → BitVec 128
abbrev Vector := Fin 4 → Lane

def block (m : Group) (i : Fin 4) := (m i).toNat + 2 ^ 128

def load (o : Layout) (m : Group) (i : Fin 4) := unpack (block m (o.index i))

structure Keys where
  r4 : Lane
  r8 : Lane

def Keys.Valid (k : Keys) (r : Nat) : Prop :=
  k.r4.tight ∧ k.r8.tight ∧ k.r4.value % (2^130 - 5) = r^4 % (2^130 - 5) ∧
    k.r8.value % (2^130 - 5) = r^8 % (2^130 - 5)

/-- Each product has five rows, the second accumulated directly into the
first. Both drivers add the last message vector before carrying. -/
def eight (o : Layout) (k : Keys) (p : Vector) (mn : Group × Group) : Vector :=
  fun i => (((p i).mul k.r8).add ((load o mn.1 i).mul k.r4) |>.add (load o mn.2 i)).reduce

def four (o : Layout) (k : Keys) (p : Vector) (m : Group) : Vector :=
  fun i => (((p i).mul k.r4).add (load o m i)).reduce

/-- The AVX2 caller holds Mcdt from before the first load through the last
store. It has no effect on the integer values. -/
def run (o : Layout) (k : Keys) (p : Vector) (chunks : List (Group × Group))
    (extra : Option Group) : Vector :=
  let q := chunks.foldl (eight o k) (p ∘ o.index)
  let z := match extra with
    | some m => four o k q m
    | none => q
  z ∘ o.index

def eval (r : Nat) (v : Fin 4 → Nat) := horner r (v 0) (v 1) (v 2) (v 3)

def serial (r h : Nat) (m : Group) :=
  horner r (h + block m 0) (block m 1) (block m 2) (block m 3)

def advance (r : Nat) (v : Fin 4 → Nat) (m : Group) : Fin 4 → Nat :=
  fun i => v i * r^4 + block m i

theorem advance_eval (r : Nat) (v : Fin 4 → Nat) (m : Group) :
    eval r (advance r v m) = serial r (eval r v) m := horner_four _ _ _ _ _ _ _ _ _

abbrev P := 2^130 - 5

private theorem product {x y u v : Nat} (h : x % P = y % P) (g : u % P = v % P) :
    x * u % P = y * v % P := by rw [Nat.mul_mod, h, g, ← Nat.mul_mod]

private theorem sum {x y u v : Nat} (h : x % P = y % P) (g : u % P = v % P) :
    (x + u) % P = (y + v) % P := by rw [Nat.add_mod, h, g, ← Nat.add_mod]

theorem eval_congr (r : Nat) {v w : Fin 4 → Nat} (h : ∀ i, v i % P = w i % P) :
    eval r v % P = eval r w % P :=
  product (sum (product (sum (product (sum (product (h 0) rfl) (h 1)) rfl)
    (h 2)) rfl) (h 3)) rfl

def Represents (o : Layout) (p : Vector) (v : Fin 4 → Nat) : Prop :=
  ∀ i, (p (o.index i)).bounded ∧ (p (o.index i)).value % P = v i % P

private theorem loaded (o : Layout) (m : Group) (i : Fin 4) :
    (load o m (o.index i)).tight ∧ (load o m (o.index i)).value = block m i := by
  rw [load, o.inverse]
  exact message (m i).isLt

theorem eight_spec {o : Layout} {r : Nat} {k : Keys} {p : Vector} {v : Fin 4 → Nat}
    (hk : k.Valid r) (hp : Represents o p v) (m n : Group) :
    Represents o (eight o k p (m,n)) (advance r (advance r v m) n) := by
  intro i
  obtain ⟨ht, he⟩ := loaded o m i
  obtain ⟨hu, hf⟩ := loaded o n i
  obtain ⟨hb, hv⟩ := fused_step (hp i).1 hk.2.1 ht hk.1 hu
  refine ⟨hb, hv.trans ?_⟩
  rw [he, hf, fuse_rhs]
  exact sum (sum (product (hp i).2 hk.2.2.2) (product rfl hk.2.2.1)) rfl
where
  fuse_rhs : ∀ i, advance r (advance r v m) n i =
      v i * r ^ 8 + block m i * r ^ 4 + block n i := fun _ => (fuse _ _ _ _).symm

theorem four_spec {o : Layout} {r : Nat} {k : Keys} {p : Vector} {v : Fin 4 → Nat}
    (hk : k.Valid r) (hp : Represents o p v) (m : Group) :
    Represents o (four o k p m) (advance r v m) := by
  intro i
  obtain ⟨ht, he⟩ := loaded o m i
  obtain ⟨hb, hv⟩ := tail_step (hp i).1 hk.1 ht
  refine ⟨hb, hv.trans ?_⟩
  rw [he]
  exact sum (product (hp i).2 hk.2.2.1) rfl

/-- One accumulated vector per pair of four-block groups. -/
theorem loop_spec {o : Layout} {r : Nat} {k : Keys} (hk : k.Valid r)
    (chunks : List (Group × Group)) {q : Vector} {v : Fin 4 → Nat} (hq : Represents o q v) :
    Represents o (chunks.foldl (eight o k) q)
      ((chunks.flatMap fun mn => [mn.1, mn.2]).foldl (advance r) v) := by
  induction chunks generalizing q v with
  | nil => exact hq
  | cons mn rest ih =>
    obtain ⟨m,n⟩ := mn
    simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact ih (eight_spec hk hq m n)

theorem serial_eval (r : Nat) (ms : List Group) (v : Fin 4 → Nat) :
    eval r (ms.foldl (advance r) v) = ms.foldl (serial r) (eval r v) := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih => rw [List.foldl_cons, List.foldl_cons, ih, advance_eval]

/-- Compare in message order, without permuting the serial specification. -/
theorem run_spec (o : Layout) {r : Nat} {k : Keys} (hk : k.Valid r)
    (chunks : List (Group × Group)) (extra : Option Group) (p : Vector) (hp : ∀ i, (p i).bounded) :
    let q := run o k p chunks extra
    (∀ i, (q i).bounded) ∧ eval r (Lane.value ∘ q) % P =
      ((chunks.flatMap fun mn => [mn.1, mn.2]) ++ extra.toList).foldl (serial r)
        (eval r (Lane.value ∘ p)) % P := by
  have hi : Represents o (p ∘ o.index) (Lane.value ∘ p) := by
    intro i
    simp only [Function.comp_apply, o.inverse]
    exact ⟨hp i, trivial⟩
  have hl := loop_spec hk chunks hi
  let ms := (chunks.flatMap fun mn => [mn.1, mn.2]) ++ extra.toList
  have ht : Represents o ((run o k p chunks extra) ∘ o.index)
      (ms.foldl (advance r) (Lane.value ∘ p)) := by
    have inv (q : Vector) : (q ∘ o.index) ∘ o.index = q := by
      funext i
      simp only [Function.comp_apply, o.inverse]
    unfold run ms
    rw [inv, List.foldl_append]
    cases extra with
    | none => exact hl
    | some m => exact four_spec hk hl m
  simp only [Represents, Function.comp_apply, o.inverse] at ht
  refine ⟨fun i => (ht i).1, ?_⟩
  rw [← serial_eval]
  exact eval_congr r (fun i => (ht i).2)

end rind.spec.poly1305.simd
