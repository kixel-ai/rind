module
public import Rind.Sha256x8Ops.Funs
public import Rind.HashSpec
@[expose] public section
set_option linter.dupNamespace false

/-!
# The x86_64 eight-way AVX2 SHA-256 block function

Aeneas stops in the loops that update the message schedule and working
state. This hand model uses AVX2 intrinsics on
registers containing the loaded bytes and words. It calls the extracted
transpose, round constants and arithmetic helpers in `Rind.Sha256x8Ops.Funs`. `admin/prove` checks the Rust
that remains modeled here against these quotes.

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
open rind.sha256x8ops.low.x86_64.sha256x8

def constants : List (BitVec 32) := K.val.map (·.bv)

theorem constants_spec : constants = rind.spec.sha256.K := by
  unfold constants rind.sha256x8ops.low.x86_64.sha256x8.K
  rfl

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

/-- The three calls in compression each pass exactly eight registers. -/
def transpose (s : List (BitVec 256)) : Result (List (BitVec 256)) := do
  if h : s.length = 8 then
    let out ← rind.sha256x8ops.low.x86_64.sha256x8.transpose (Std.Array.from s h)
    ok out.val
  else fail .panic

/-- SIMD registers for the working state and circular schedule. -/
structure Work where
  regs : List (BitVec 256)
  msg : Nat → BitVec 256

/-- One schedule expansion, overwriting the oldest word once the input words are used. -/
def scheduleStep (m : Nat → BitVec 256) (i : Nat) : Result (Nat → BitVec 256) :=
  if i < 16 then ok m else do
    let sigma1 ← small_sigma1 (m ((i - 2) % 16))
    let x ← add sigma1 (m ((i - 7) % 16))
    let sigma0 ← small_sigma0 (m ((i - 15) % 16))
    let y ← add sigma0 (m (i % 16))
    let word ← add x y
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
  let sigma1 ← big_sigma1 e
  let h1 ← add h sigma1
  let chWord ← ch e f g
  let h2 ← add h1 chWord
  let k ← _mm256_set1_epi32 ⟨constants[i]!⟩
  let kw ← add k (w (i % 16))
  let t ← add h2 kw
  let d' ← add d t
  let sigma0 ← big_sigma0 a
  let majWord ← maj a b c
  let t2 ← add sigma0 majWord
  let h' ← add t t2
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
  let sums ← (List.zip r.regs init).mapM fun (a, b) => add a b
  let rows ← transpose sums
  ok (rows.map fun row => (List.range 8).map (lane32x8 row))

end rind.x86_64.sha256x8_model

namespace rind.x86_64.low.x86_64.sha256x8

open Aeneas Aeneas.Std Result

/-- The model of Rust's `compress`, with the state returned after the mutable borrow. -/
def compress (states : Std.Array (Std.Array U32 8#usize) 8#usize)
    (blocks : Std.Array (Std.Array U8 64#usize) 8#usize) :
    Result (Std.Array (Std.Array U32 8#usize) 8#usize) := do
  let rows ← sha256x8_model.compress
    (fun j i => ((states[j.val]'(by simp)).val[i.val]'(by simp)).bv)
    (fun j => (blocks[j.val]'(by simp)).val.map UScalar.bv)
  ok (Std.Array.make 8#usize (List.ofFn fun (j : Fin 8) =>
    Std.Array.make 8#usize (List.ofFn fun (i : Fin 8) => (⟨(rows[j.val]!)[i.val]!⟩ : U32))))

end rind.x86_64.low.x86_64.sha256x8
