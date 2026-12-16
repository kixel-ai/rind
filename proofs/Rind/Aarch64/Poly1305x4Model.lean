module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Poly1305x4NeonOps.Funs
@[expose] public section
set_option linter.style.nameCheck false

/-!
# The aarch64 four-way NEON Poly1305 driver

`low::aarch64::poly1305::run_neon` loads and stores through raw pointers, which
Aeneas cannot translate, so this models it, `KeyVec::pack` and its loads by
hand over NEON registers, and calls the translated arithmetic, `mul_5x5`,
`mac_5x5`, `addw` and `reduce_neon`, in `Rind.Poly1305x4NeonOps.Funs`.
`admin/prove` checks the Rust it models against these quotes.

```rust
struct KeyVec {
    k0123: uint32x4_t,
    k4s: uint32x4_t,
    k54: uint32x4_t,
}

impl KeyVec {
    #[inline(always)]
    unsafe fn pack(k: &[u32; 5]) -> Self {
        let k0123_arr = [k[0], k[1], k[2], k[3]];
        let k4s_arr = [
            k[4],
            k[1].wrapping_mul(5),
            k[2].wrapping_mul(5),
            k[3].wrapping_mul(5),
        ];
        let k54_arr = [k[4].wrapping_mul(5), 0, 0, 0];
        // SAFETY: each array is 16 readable bytes and NEON is enabled.
        unsafe {
            Self {
                k0123: vld1q_u32(k0123_arr.as_ptr()),
                k4s: vld1q_u32(k4s_arr.as_ptr()),
                k54: vld1q_u32(k54_arr.as_ptr()),
            }
        }
    }
}

unsafe fn run_neon(
    state: &mut [[u32; 4]; 5],
    r4: &[u32; 5],
    r8: &[u32; 5],
    chunks8: &[[u8; 128]],
    extra4: Option<&[u8; 64]>,
) {
    // SAFETY: each `state[i]` is 16 readable bytes and NEON is enabled.
    let mut p = unsafe {
        [
            vld1q_u32(state[0].as_ptr()),
            vld1q_u32(state[1].as_ptr()),
            vld1q_u32(state[2].as_ptr()),
            vld1q_u32(state[3].as_ptr()),
            vld1q_u32(state[4].as_ptr()),
        ]
    };

    // SAFETY: NEON is enabled.
    let (a, b, mask26_32, hibit_32, mask26_64) = unsafe {
        (
            KeyVec::pack(r8),
            KeyVec::pack(r4),
            vdupq_n_u32(0x03ff_ffff),
            vdupq_n_u32(1 << 24),
            vdupq_n_u64(0x03ff_ffff),
        )
    };

    for chunk in chunks8 {
        // SAFETY: `chunk` is 128 readable bytes and NEON is enabled.
        p = unsafe { step_8blocks(p, chunk, a, b, mask26_32, hibit_32, mask26_64) };
    }
    if let Some(chunk4) = extra4 {
        // SAFETY: `chunk4` is 64 readable bytes and NEON is enabled.
        p = unsafe { step_4blocks(p, chunk4, b, mask26_32, hibit_32, mask26_64) };
    }

    // SAFETY: each `state[i]` is 16 writable bytes and NEON is enabled.
    unsafe {
        vst1q_u32(state[0].as_mut_ptr(), p[0]);
        vst1q_u32(state[1].as_mut_ptr(), p[1]);
        vst1q_u32(state[2].as_mut_ptr(), p[2]);
        vst1q_u32(state[3].as_mut_ptr(), p[3]);
        vst1q_u32(state[4].as_mut_ptr(), p[4]);
    }
}

unsafe fn load_4blocks_neon(
    ptr: *const u8,
    mask26: uint32x4_t,
    hibit: uint32x4_t,
) -> [uint32x4_t; 5] {
    // SAFETY: caller guarantees 64 readable bytes at `ptr`; `stdarch`'s
    // `vld4q_u32` lowers to an `align 1` load on AArch64.
    let w = unsafe { vld4q_u32(ptr.cast()) };
    let w0 = w.0;
    let w1 = w.1;
    let w2 = w.2;
    let w3 = w.3;

    // SAFETY: NEON is enabled on the `aarch64` backend.
    unsafe {
        let m0 = vandq_u32(w0, mask26);
        let m1 = vandq_u32(vsliq_n_u32::<6>(vshrq_n_u32::<26>(w0), w1), mask26);
        let m2 = vandq_u32(vsliq_n_u32::<12>(vshrq_n_u32::<20>(w1), w2), mask26);
        let m3 = vandq_u32(vsliq_n_u32::<18>(vshrq_n_u32::<14>(w2), w3), mask26);
        let m4 = vorrq_u32(vshrq_n_u32::<8>(w3), hibit);
        [m0, m1, m2, m3, m4]
    }
}

unsafe fn step_8blocks(
    p: [uint32x4_t; 5],
    chunk: &[u8; 128],
    a: KeyVec,
    b: KeyVec,
    mask26_32: uint32x4_t,
    hibit_32: uint32x4_t,
    mask26_64: uint64x2_t,
) -> [uint32x4_t; 5] {
    // SAFETY: NEON is enabled; `chunk` is 128 readable bytes.
    unsafe {
        let d = mul_5x5(p, a);
        let m1 = load_4blocks_neon(chunk.as_ptr(), mask26_32, hibit_32);
        let d = mac_5x5(d, m1, b);
        let m2 = load_4blocks_neon(chunk.as_ptr().add(64), mask26_32, hibit_32);
        let d = [
            addw(d[0], m2[0]),
            addw(d[1], m2[1]),
            addw(d[2], m2[2]),
            addw(d[3], m2[3]),
            addw(d[4], m2[4]),
        ];
        reduce_neon(d, mask26_64)
    }
}

unsafe fn step_4blocks(
    p: [uint32x4_t; 5],
    chunk4: &[u8; 64],
    b: KeyVec,
    mask26_32: uint32x4_t,
    hibit_32: uint32x4_t,
    mask26_64: uint64x2_t,
) -> [uint32x4_t; 5] {
    // SAFETY: NEON is enabled; `chunk4` is 64 readable bytes.
    unsafe {
        let d = mul_5x5(p, b);
        let m = load_4blocks_neon(chunk4.as_ptr(), mask26_32, hibit_32);
        let d = [
            addw(d[0], m[0]),
            addw(d[1], m[1]),
            addw(d[2], m[2]),
            addw(d[3], m[3]),
            addw(d[4], m[4]),
        ];
        reduce_neon(d, mask26_64)
    }
}

```
-/

open Aeneas Aeneas.Std Result rind.simd

namespace rind.aarch64.poly1305x4_model

open core.core_arch.arm_shared.neon.generated
open rind.poly1305x4neonops.low.aarch64.poly1305

/-- A NEON register. -/
abbrev V := BitVec 128

/-- A row of doublewords over two registers, the low two lanes first. -/
abbrev W := V × V

/-- `vld1q_u32`: the four words, the first in lane 0. -/
def loadWords (a : Std.Array U32 4#usize) : V := ofLanes32 fun i => (a.val[i]!).bv

/-- `vst1q_u32`: the four words, lane 0 first. -/
def storeWords (v : V) : Std.Array U32 4#usize :=
  Std.Array.make 4#usize [⟨lane32 v 0⟩, ⟨lane32 v 1⟩, ⟨lane32 v 2⟩, ⟨lane32 v 3⟩]

/-- `KeyVec::pack`. -/
def pack (k : Std.Array U32 5#usize) : KeyVec where
  k0123 := loadWords (Std.Array.make 4#usize [k.val[0]!, k.val[1]!, k.val[2]!, k.val[3]!])
  k4s := loadWords (Std.Array.make 4#usize [k.val[4]!, core.num.U32.wrapping_mul k.val[1]! 5#u32,
    core.num.U32.wrapping_mul k.val[2]! 5#u32, core.num.U32.wrapping_mul k.val[3]! 5#u32])
  k54 := loadWords (Std.Array.make 4#usize [core.num.U32.wrapping_mul k.val[4]! 5#u32, 0#u32, 0#u32, 0#u32])

/-- Register `r` of `vld4q_u32`'s four from `offset`, `LD4`: word `r` of each
16 bytes. -/
def ld4 (b : List U8) (offset r : Nat) : V :=
  ofLanes32 fun i => lane32 (loadBytes ((b.drop (offset + 16 * i)).take 16)) r

/-- `load_4blocks_neon` of the 64 bytes from `offset`. -/
def load4 (b : List U8) (offset : Nat) (mask26 hibit : V) : Result (Std.Array V 5#usize) := do
  let w0 := ld4 b offset 0
  let w1 := ld4 b offset 1
  let w2 := ld4 b offset 2
  let w3 := ld4 b offset 3
  let m0 ← vandq_u32 w0 mask26
  let x1 ← vshrq_n_u32 26#i32 w0
  let y1 ← vsliq_n_u32 6#i32 x1 w1
  let m1 ← vandq_u32 y1 mask26
  let x2 ← vshrq_n_u32 20#i32 w1
  let y2 ← vsliq_n_u32 12#i32 x2 w2
  let m2 ← vandq_u32 y2 mask26
  let x3 ← vshrq_n_u32 14#i32 w2
  let y3 ← vsliq_n_u32 18#i32 x3 w3
  let m3 ← vandq_u32 y3 mask26
  let x4 ← vshrq_n_u32 8#i32 w3
  let m4 ← vorrq_u32 x4 hibit
  ok (Std.Array.make 5#usize [m0, m1, m2, m3, m4])

/-- The message's limbs added to the columns. -/
def addLimbs (d : Std.Array W 5#usize) (m : Std.Array V 5#usize) : Result (Std.Array W 5#usize) := do
  let d0 ← addw d.val[0]! m.val[0]!
  let d1 ← addw d.val[1]! m.val[1]!
  let d2 ← addw d.val[2]! m.val[2]!
  let d3 ← addw d.val[3]! m.val[3]!
  let d4 ← addw d.val[4]! m.val[4]!
  ok (Std.Array.make 5#usize [d0, d1, d2, d3, d4])

/-- `step_8blocks`. -/
def step8 (a b : KeyVec) (mask26 hibit mask26_64 : V) (p : Std.Array V 5#usize)
    (chunk : Std.Array U8 128#usize) : Result (Std.Array V 5#usize) := do
  let d ← mul_5x5 p a
  let m1 ← load4 chunk.val 0 mask26 hibit
  let d ← mac_5x5 d m1 b
  let m2 ← load4 chunk.val 64 mask26 hibit
  let d ← addLimbs d m2
  reduce_neon d mask26_64

/-- `step_4blocks`. -/
def step4 (b : KeyVec) (mask26 hibit mask26_64 : V) (p : Std.Array V 5#usize)
    (chunk : Std.Array U8 64#usize) : Result (Std.Array V 5#usize) := do
  let d ← mul_5x5 p b
  let m ← load4 chunk.val 0 mask26 hibit
  let d ← addLimbs d m
  reduce_neon d mask26_64

/-- `run_neon`, with the lanes it writes back. -/
def run (state : Std.Array (Std.Array U32 4#usize) 5#usize) (r4 r8 : Std.Array U32 5#usize)
    (chunks8 : Slice (Std.Array U8 128#usize)) (extra4 : Option (Std.Array U8 64#usize)) :
    Result (Std.Array (Std.Array U32 4#usize) 5#usize) := do
  let p := Std.Array.make 5#usize [loadWords state.val[0]!, loadWords state.val[1]!, loadWords state.val[2]!,
    loadWords state.val[3]!, loadWords state.val[4]!]
  let a := pack r8
  let b := pack r4
  let mask26_32 ← vdupq_n_u32 0x3ffffff#u32
  let hibit_32 ← vdupq_n_u32 0x1000000#u32
  let mask26_64 ← vdupq_n_u64 0x3ffffff#u64
  let p ← chunks8.val.foldlM (step8 a b mask26_32 hibit_32 mask26_64) p
  let p ← match extra4 with
    | none => ok p
    | some chunk4 => step4 b mask26_32 hibit_32 mask26_64 p chunk4
  ok (Std.Array.make 5#usize [storeWords p.val[0]!, storeWords p.val[1]!, storeWords p.val[2]!,
    storeWords p.val[3]!, storeWords p.val[4]!])

end rind.aarch64.poly1305x4_model
