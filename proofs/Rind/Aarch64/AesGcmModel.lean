module
public import Aeneas
public import Rind.Aarch64.Aes.Types
public import Rind.Aarch64.NeonModel
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# rind's NEON GHASH call and one-pass AES-GCM, modelled by hand

These transmute between vectors, integers, and word arrays, load and store
through raw pointers, split slices with `as_chunks` and `chunks_mut`, and zip
iterators, which Aeneas cannot translate, so the translation leaves them
opaque and this file models them over `Rind.Aarch64.Neon`'s intrinsics, each
statement as the Rust runs it. A `u128` and the vector it is transmuted to
are the same 128 bits, lane 0 least significant, as both are little endian.
`admin/prove` fails unless these quotes are still that Rust, so a change to
it is a change to this model:

```rust
macro_rules! mul {
    ($lo:ident, $mi:ident, $hi:ident, $x:expr, $hs:expr, $m:expr, $mul_m:ident) => {
        let x = $x;
        let xs = vextq_u64(x, x, 1);

        let tlo = vmull_high_p64_fix(xs, $hs);
        $lo = veorq_u64(tlo, $lo);

        let xx = veorq_u64(xs, x);

        let thi = vmull_p64_fix(xs, $hs);
        $hi = veorq_u64(thi, $hi);

        let tmi = $mul_m(xx, $m);
        $mi = veorq_u64(tmi, $mi);
    };
}

macro_rules! reduce {
    ($lo:ident, $mi:ident, $hi:ident) => {{
        let $mi = veorq_u64($mi, $lo);
        let $mi = veorq_u64($mi, $hi);

        let ls = vextq_u64($lo, $lo, 1);
        let $lo = vmull_p64_fix(GF128_POLY_HI, $lo);
        let $mi = veorq_u64($mi, ls);
        let $mi = veorq_u64($mi, $lo);

        let ms = vextq_u64($mi, $mi, 1);
        let $mi = vmull_p64_fix(GF128_POLY_HI, $mi);
        let $hi = veorq_u64($hi, ms);
        let $hi = veorq_u64($hi, $mi);
        $hi
    }};
}

pub(crate) struct Aggregate<'a> {
    table: &'a PmullTable,
    /// The power of H the next block is multiplied by, or zero when it
    /// starts a group.
    power: usize,
    lo: uint64x2_t,
    mi: uint64x2_t,
    hi: uint64x2_t,
}

impl<'a> Aggregate<'a> {
    /// Starts a hash of `n` blocks, at least one.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "n > 0 is asserted, so (n - 1) % 8 + 1 is 1 to 8"
    )]
    pub(crate) fn new(table: &'a PmullTable, n: usize) -> Self {
        assert!(n > 0);
        Self {
            table,
            power: (n - 1) % 8 + 1,
            lo: zero(),
            mi: zero(),
            hi: zero(),
        }
    }

    /// Adds the next block, in memory order.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "power is 0 to 8 and reset to 8 at 0, so power - 1 < 8 = POWERS.len(), whose entries index the \
                  12 vectors and 24 words of htable"
    )]
    #[target_feature(enable = "neon,aes")]
    #[inline]
    pub(crate) fn add(&mut self, block: uint8x16_t) {
        // For H^p, `htable`'s index of its swapped halves, and of the 64-bit
        // word holding its Karatsuba middle term.
        const POWERS: [(usize, usize); 8] = [
            (0, 2),
            (2, 3),
            (3, 8),
            (5, 9),
            (6, 14),
            (8, 15),
            (9, 20),
            (11, 21),
        ];
        let (mut lo, mut mi, mut hi) = (self.lo, self.mi, self.hi);
        let mut x = reverse(block);
        if self.power == 0 {
            x = veorq_u64(x, reduce!(lo, mi, hi));
            (lo, mi, hi) = (zero(), zero(), zero());
            self.power = 8;
        }
        self.power -= 1;
        let (hs, m) = POWERS[self.power];
        mul!(
            lo,
            mi,
            hi,
            x,
            from_words(self.table.htable[hs]),
            vdupq_n_u64(self.table.htable[m / 2][m % 2]),
            vmull_p64_fix
        );
        (self.lo, self.mi, self.hi) = (lo, mi, hi);
    }

    /// The hash, in memory order.
    #[target_feature(enable = "neon,aes")]
    #[inline]
    pub(crate) fn finish(self) -> uint8x16_t {
        let (lo, mi, hi) = (self.lo, self.mi, self.hi);
        vreinterpretq_u8_u64(reverse(vreinterpretq_u8_u64(reduce!(lo, mi, hi))))
    }
}

fn neon_add(table: &NeonTable, xi: &mut [u8; 16], bytes: &[u8]) {
    let (blocks, tail) = bytes.as_chunks::<16>();
    table.ghash(xi, blocks);
    if !tail.is_empty() {
        let mut last = [0u8; 16];
        #[expect(
            clippy::indexing_slicing,
            reason = "an as_chunks::<16> tail is under 16 bytes"
        )]
        last[..tail.len()].copy_from_slice(tail);
        table.ghash(xi, &[last]);
    }
}

fn reverse(block: uint8x16_t) -> uint64x2_t {
    let r = vreinterpretq_u64_u8(vrev64q_u8(block));
    vextq_u64(r, r, 1)
}

fn vmull_p64_fix(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let a = vgetq_lane_u64::<0>(a);
    let b = vgetq_lane_u64::<0>(b);
    let p = vmull_p64(a, b);
    // SAFETY: uint64x2_t and u128 have the same representation
    unsafe { mem::transmute(p) }
}

fn vmull_high_p64_fix(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
    let a = vgetq_lane_u64::<1>(a);
    let b = vgetq_lane_u64::<1>(b);
    let p = vmull_p64(a, b);
    // SAFETY: uint64x2_t and u128 have the same representation
    unsafe { mem::transmute(p) }
}

fn zero() -> uint64x2_t {
    // SAFETY: u128 and uint64x2_t have the same size and meaning of bits
    unsafe { mem::transmute(0u128) }
}

fn from_u128(u: u128) -> uint64x2_t {
    // SAFETY: u128 and uint64x2_t have the same size and meaning of bits
    unsafe { mem::transmute(u) }
}

fn to_u128(u: uint64x2_t) -> u128 {
    // SAFETY: u128 and uint64x2_t have the same size and meaning of bits
    unsafe { mem::transmute(u) }
}

const GF128_POLY_HI: uint64x2_t =
    unsafe { mem::transmute(0xc2000000_00000000_c2000000_00000000u128) };

const GF128_POLY_CARRY_MASK: uint64x2_t =
    unsafe { mem::transmute(0xc2000000_00000001_00000000_00000001u128) };

fn short<const ENC: bool, const ROUND_KEYS: usize>(
    round_keys: &[RoundKey; ROUND_KEYS],
    table: &PmullTable,
    y0: [u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    let blocks = aad.len().div_ceil(16) + cipher_inout.len().div_ceil(16) + 1;
    let mut ghash = Aggregate::new(table, blocks);

    let y0_block = load(&y0);
    let tag_mask = encrypt(round_keys, y0_block);
    for chunk in aad.chunks(16) {
        ghash.add(load(chunk));
    }

    let y0_ctr = u32::from_be_bytes([y0[12], y0[13], y0[14], y0[15]]);
    let y0_words = vreinterpretq_u32_u8(y0_block);
    for (i, chunk) in (1u32..).zip(cipher_inout.chunks_mut(16)) {
        let counter = vsetq_lane_u32::<3>(y0_ctr.wrapping_add(i).to_be(), y0_words);
        let keystream = encrypt(round_keys, vreinterpretq_u8_u32(counter));
        let input = load(chunk);
        if !ENC {
            ghash.add(input);
        }
        let output = veorq_u8(input, keystream);
        store(chunk, output);
        if ENC {
            // The keystream past a short chunk is no ciphertext.
            ghash.add(vandq_u8(output, load(&KEEP[16 - chunk.len()..][..16])));
        }
    }
    ghash.add(load(&lengths(aad.len(), cipher_inout.len())));

    let mut tag = [0u8; 16];
    store(&mut tag, veorq_u8(tag_mask, ghash.finish()));
    tag
}

static KEEP: [u8; 32] = {
    let mut keep = [0; 32];
    let mut i = 0;
    while i < 16 {
        keep[i] = 0xff;
        i += 1;
    }
    keep
};

fn encrypt<const N: usize>(round_keys: &[RoundKey; N], mut block: uint8x16_t) -> uint8x16_t {
    let [rounds @ .., penultimate, last] = round_keys.as_slice() else {
        unreachable!()
    };
    for rk in rounds {
        block = vaesmcq_u8(vaeseq_u8(block, super::aes::load(rk)));
    }
    veorq_u8(
        vaeseq_u8(block, super::aes::load(penultimate)),
        super::aes::load(last),
    )
}

fn load(bytes: &[u8]) -> uint8x16_t {
    if let Ok(block) = <&[u8; 16]>::try_from(bytes) {
        // SAFETY: `block` is 16 readable bytes.
        return unsafe { vld1q_u8(block.as_ptr()) };
    }

    // A shorter one in at most four moves through general registers, as a
    // `memcpy` call would spill every vector register, and its bytes stored
    // to the stack would not forward to one vector load.
    let mut word = 0u128;
    let mut at = 0;
    for size in [8, 4, 2, 1] {
        if bytes.len() & size != 0 {
            let mut part = [0u8; 8];
            part[..size].copy_from_slice(&bytes[at..at + size]);
            word |= u128::from(u64::from_le_bytes(part)) << (8 * at);
            at += size;
        }
    }
    // SAFETY: u128 and uint8x16_t have the same size, and both are little
    // endian.
    unsafe { mem::transmute(word) }
}

fn store(bytes: &mut [u8], block: uint8x16_t) {
    if let Ok(out) = <&mut [u8; 16]>::try_from(&mut *bytes) {
        // SAFETY: `out` is 16 writable bytes.
        return unsafe { vst1q_u8(out.as_mut_ptr(), block) };
    }

    // SAFETY: as in `load`.
    let word: u128 = unsafe { mem::transmute(block) };
    let mut at = 0;
    for size in [8, 4, 2, 1] {
        if bytes.len() & size != 0 {
            let part = ((word >> (8 * at)) as u64).to_le_bytes();
            bytes[at..at + size].copy_from_slice(&part[..size]);
            at += size;
        }
    }
}

fn stitched<const ENC: bool>(
    key: &HwKey,
    table: &PmullTable,
    tag: &mut [u8; 16],
    counter: &mut [u8; 16],
    blocks: &mut [[u8; 16]],
) {
    if blocks.is_empty() {
        return;
    }
    let htable = &table.htable;
    let [htable4 @ .., _, _, _, _, _, _] = htable;
    let (inout, len) = (blocks.as_mut_ptr(), blocks.len());
    // s2n-bignum's `_alt` kernels' theorems require `inout` plus its length
    // to be below 2^63, since the kernels compare their pointers as signed
    // integers. A pointer tag setting bit 63, as Android's heap tags (`0xB4`
    // in the top byte) do, breaks that, and the four-way kernels, whose
    // theorems don't, run instead. A slice is at most `isize::MAX` bytes, so
    // the subtraction can't wrap.
    let low = inout.addr() < (1 << 63) - size_of_val(blocks);
    // SAFETY: only a `HaveCryptoExt` token builds a `HwKey`, proving the
    // `aes` cpu feature, `eight_way` proves `sha3`, and `inout` is valid
    // for reads and writes of `len` blocks. s2n-bignum's kernels' theorems
    // (`AES*_GCM_*_NOIBT_SUBROUTINE_{CORRECT,SAFE}`) take the input and
    // output either equal, as here, or disjoint, and every other buffer
    // is a separate borrow; `low` meets the `_alt` ones' address bound.
    // The AES-192 copies' Lean theorems (`KernelPre`) take them in place
    // too, with no bound on their address.
    unsafe {
        match (key, ENC, table.eight_way) {
            (HwKey::Aes128(k), true, Some(_)) if low => {
                aes128_gcm_enc_alt(inout, len, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes128(k), false, Some(_)) if low => {
                aes128_gcm_dec_alt(inout, len, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes128(k), true, _) => {
                aes128_gcm_enc(inout, len, tag, counter, k.round_keys(), htable4)
            }
            (HwKey::Aes128(k), false, _) => {
                aes128_gcm_dec(inout, len, tag, counter, k.round_keys(), htable4)
            }
            (HwKey::Aes256(k), true, Some(_)) if low => {
                aes256_gcm_enc_alt(inout, len, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), false, Some(_)) if low => {
                aes256_gcm_dec_alt(inout, len, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), true, _) => {
                aes256_gcm_enc(inout, len, tag, counter, k.round_keys(), htable4)
            }
            (HwKey::Aes256(k), false, _) => {
                aes256_gcm_dec(inout, len, tag, counter, k.round_keys(), htable4)
            }
            (HwKey::Aes192(k), true, Some(_)) => {
                let (key, ivec, xi) = (k.round_keys(), counter, tag);
                asm_call!(unsafe extern "C" aesv8_gcm_8x_enc_192(inout, len * 128, inout, xi, ivec, key, htable));
            }
            (HwKey::Aes192(k), false, Some(_)) => {
                let (key, ivec, xi) = (k.round_keys(), counter, tag);
                asm_call!(unsafe extern "C" aesv8_gcm_8x_dec_192(inout, len * 128, inout, xi, ivec, key, htable));
            }
            (HwKey::Aes192(_), _, None) => unreachable!("composed above"),
        }
    }
}

```
-/

namespace rind.aarch64.aes

open rind.vale rind.simd core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated

local notation "V" => core.core_arch.arm_shared.neon.uint64x2_t

def bytesOf (v : BitVec 128) : Std.Array U8 16#usize :=
  Std.Array.make 16#usize (storeBytes v) (by simp [storeBytes, leQuad32ToBytes])

def wordsOf (v : BitVec 128) : Std.Array U64 2#usize :=
  Std.Array.make 2#usize [⟨lo v⟩, ⟨hi v⟩] (by simp)

@[simp] theorem loadBytes_bytesOf (v : BitVec 128) : loadBytes (bytesOf v).val = v := by
  change loadBytes (storeBytes v).val = v
  exact rind.vale.load_store v

@[simp] theorem bytesOf_loadBytes (b : Std.Array U8 16#usize) : bytesOf (loadBytes b.val) = b := by
  apply Std.Array.ext
  simp only [bytesOf, Std.Array.make_val, storeBytes, Std.Array.from_val]
  change (leQuad32ToBytes (leBytesToQuad32 (b.val.map U8.bv))).map (fun b => (⟨b⟩ : Std.U8)) = b.val
  rw [leQuad32ToBytes_leBytesToQuad32' _ (by simp)]
  have hmap : ∀ l : List Std.U8, l.map (fun x => (x.bv#uscalar : Std.U8)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      apply congrArg₂ List.cons
      · exact U8.bv_eq_imp_eq _ _ rfl
      · exact ih
  simpa [List.map_map, Function.comp_def] using hmap b.val

/-! ## Transmutes and constants -/

/-- `zero`. -/
def low.aarch64.ghash.zero : Result V := ok 0

/-- `from_u128`: the same bits. -/
def low.aarch64.ghash.from_u128 (u : Std.U128) : Result V := ok u.bv

/-- `to_u128`: the same bits. -/
def low.aarch64.ghash.to_u128 (u : V) : Result Std.U128 := ok ⟨u⟩

/-- `GF128_POLY_HI`. -/
def low.aarch64.ghash.GF128_POLY_HI : Result V := ok 0xc2000000_00000000_c2000000_00000000#128

/-- `GF128_POLY_CARRY_MASK`. -/
def low.aarch64.ghash.GF128_POLY_CARRY_MASK : Result V := ok 0xc2000000_00000001_00000000_00000001#128

/-- `vmull_p64_fix`: `PMULL` of the low lanes. -/
def low.aarch64.ghash.vmull_p64_fix (a b : V) : Result V := do
  let a ← vgetq_lane_u64 0#i32 a
  let b ← vgetq_lane_u64 0#i32 b
  let p ← vmull_p64 a b
  ok p.bv

/-- `vmull_high_p64_fix`: `PMULL` of the high lanes. -/
def low.aarch64.ghash.vmull_high_p64_fix (a b : V) : Result V := do
  let a ← vgetq_lane_u64 1#i32 a
  let b ← vgetq_lane_u64 1#i32 b
  let p ← vmull_p64 a b
  ok p.bv

/-! ## `mul!`, `reduce!`, and the multiplies -/

/-- `mul!`, adding `x` times the power whose halves `hs` holds swapped, its
middle term the lane of `m` that `mul_m` reads: `vmull_high_p64_fix` if
`high`, else `vmull_p64_fix`. -/
def low.aarch64.ghash.mulStep (lo mi hi x hs m : V) (high : Bool) : Result (V × V × V) := do
  let xs ← vextq_u64 1#i32 x x
  let tlo ← low.aarch64.ghash.vmull_high_p64_fix xs hs
  let lo ← veorq_u64 tlo lo
  let xx ← veorq_u64 xs x
  let thi ← low.aarch64.ghash.vmull_p64_fix xs hs
  let hi ← veorq_u64 thi hi
  let tmi ← if high then low.aarch64.ghash.vmull_high_p64_fix xx m
    else low.aarch64.ghash.vmull_p64_fix xx m
  let mi ← veorq_u64 tmi mi
  ok (lo, mi, hi)

/-- `reduce!`. -/
def low.aarch64.ghash.reduce (lo mi hi : V) : Result V := do
  let mi ← veorq_u64 mi lo
  let mi ← veorq_u64 mi hi
  let ls ← vextq_u64 1#i32 lo lo
  let poly ← low.aarch64.ghash.GF128_POLY_HI
  let lo ← low.aarch64.ghash.vmull_p64_fix poly lo
  let mi ← veorq_u64 mi ls
  let mi ← veorq_u64 mi lo
  let ms ← vextq_u64 1#i32 mi mi
  let mi ← low.aarch64.ghash.vmull_p64_fix poly mi
  let hi ← veorq_u64 hi ms
  veorq_u64 hi mi

/-! ## `neon_add` -/

/-- `neon_add`: aws-lc's NEON GHASH, as `Rind.Aarch64.NeonModel` gives it, of
the whole blocks and then the zero-padded tail, from and back to the running
hash's big-endian bytes. -/
def low.aarch64.ghash.neon_add (table : low.aarch64.ghash_neon_armv8.NeonTable) (xi : Std.Array U8 16#usize)
    (bytes : Slice U8) : Result (Std.Array U8 16#usize) :=
  let x := low.aarch64.ghash_neon_armv8.ghash table (blockBE xi.val) ((chunksOf 16 bytes.val).map blockBE)
  let tail := chunksRest 16 bytes.val
  let x := if tail = [] then x else low.aarch64.ghash_neon_armv8.ghash table x [tailBlock tail]
  ok (core.num.U128.to_be_bytes ⟨x⟩)

/-! ## `Aggregate` -/

/-- `Aggregate`: its table, the power of H the next block is multiplied by
(`usize` in Rust, whose arithmetic here stays within 0 to 8), and the
Karatsuba terms summed so far. -/
structure low.aarch64.ghash.Aggregate where
  table : low.aarch64.ghash.PmullTable
  power : Nat
  lo : V
  mi : V
  hi : V

/-- `Aggregate::new`, which panics on no blocks. -/
def low.aarch64.ghash.Aggregate.new (table : low.aarch64.ghash.PmullTable) (n : Nat) :
    Result low.aarch64.ghash.Aggregate := do
  if n > 0 then
    let z ← low.aarch64.ghash.zero
    ok { table, power := (n - 1) % 8 + 1, lo := z, mi := z, hi := z }
  else fail .panic

/-- `reverse`. -/
def low.aarch64.ghash.reverse (block : core.core_arch.arm_shared.neon.uint8x16_t) : Result V := do
  let r ← vrev64q_u8 block
  let r ← vreinterpretq_u64_u8 r
  vextq_u64 1#i32 r r

/-- `Aggregate::add`'s `POWERS`. -/
def low.aarch64.ghash.Aggregate.POWERS : List (Nat × Nat) :=
  [(0, 2), (2, 3), (3, 8), (5, 9), (6, 14), (8, 15), (9, 20), (11, 21)]

/-- Word `m` of `htable` transmuted to `[u64; 24]`: lane `m % 2` of entry
`m / 2`, the low lane first. -/
def low.aarch64.ghash.word (htable : List (Std.Array U64 2#usize)) (m : Nat) : Std.U64 :=
  htable[m / 2]!.val[m % 2]!

def low.aarch64.ghash.wordsToV (words : Std.Array U64 2#usize) : V :=
  ⟨(words.val[1]!.bv ++ words.val[0]!.bv).toFin⟩

/-- `Aggregate::add`. -/
def low.aarch64.ghash.Aggregate.add (self : low.aarch64.ghash.Aggregate)
    (block : core.core_arch.arm_shared.neon.uint8x16_t) : Result low.aarch64.ghash.Aggregate := do
  let x ← low.aarch64.ghash.reverse block
  let (x, lo, mi, hi, power) ← if self.power = 0 then do
      let r ← low.aarch64.ghash.reduce self.lo self.mi self.hi
      let x ← veorq_u64 x r
      let z ← low.aarch64.ghash.zero
      ok (x, z, z, z, 8)
    else ok (x, self.lo, self.mi, self.hi, self.power)
  let power := power - 1
  let (hs, m) := low.aarch64.ghash.Aggregate.POWERS[power]!
  let t := self.table.htable.val
  let md ← vdupq_n_u64 (low.aarch64.ghash.word t m)
  let (lo, mi, hi) ← low.aarch64.ghash.mulStep lo mi hi x (low.aarch64.ghash.wordsToV t[hs]!) md false
  ok { self with power, lo, mi, hi }

/-- `Aggregate::finish`. -/
def low.aarch64.ghash.Aggregate.finish (self : low.aarch64.ghash.Aggregate) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := do
  let r ← low.aarch64.ghash.reduce self.lo self.mi self.hi
  let r ← vreinterpretq_u8_u64 r
  let r ← low.aarch64.ghash.reverse r
  vreinterpretq_u8_u64 r

/-! ## The one-pass AES-GCM -/

/-- `encrypt`: AES of `block` under the round keys, which panics on fewer
than two. -/
def low.aarch64.aes_gcm.encrypt (round_keys : List core.core_arch.arm_shared.neon.uint8x16_t)
    (block : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint8x16_t := do
  if round_keys.length < 2 then fail .panic
  else
    let block ← (round_keys.take (round_keys.length - 2)).foldlM
      (fun b rk => do let b ← vaeseq_u8 b rk; vaesmcq_u8 b) block
    let b ← vaeseq_u8 block round_keys[round_keys.length - 2]!
    veorq_u8 b round_keys[round_keys.length - 1]!

/-- `load`'s moves of a slice shorter than a block, by the sizes in turn: the
word so far and how many bytes it holds. `bytes[at..pos + size]` is in
bounds, since the sizes taken sum to the length. -/
def low.aarch64.aes_gcm.loadParts (bytes : List U8) : List Nat → BitVec 128 × Nat → BitVec 128 × Nat
  | [], acc => acc
  | size :: sizes, (word, pos) =>
    low.aarch64.aes_gcm.loadParts bytes sizes
      (if bytes.length &&& size ≠ 0 then
        let part := (bytes.drop pos).take size ++ List.replicate (8 - size) 0#u8
        (word ||| (loadBytes part <<< (8 * pos)), pos + size)
      else (word, pos))

/-- `load`: a whole block's 16 bytes, or a shorter slice moved through a
`u128` by `u64::from_le_bytes` of zero-padded parts of 8, 4, 2, and 1 bytes,
the first byte least significant. -/
def low.aarch64.aes_gcm.load (bytes : List U8) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  if bytes.length = 16 then ok (loadBytes bytes)
  else ok (low.aarch64.aes_gcm.loadParts bytes [8, 4, 2, 1] (0, 0)).1

/-- `store`'s moves into a slice shorter than a block, by the sizes in turn:
the bytes so far and how many it has written. -/
def low.aarch64.aes_gcm.storeParts (n : Nat) (word : BitVec 128) : List Nat → List U8 × Nat → List U8 × Nat
  | [], acc => acc
  | size :: sizes, (out, pos) =>
    low.aarch64.aes_gcm.storeParts n word sizes
      (if n &&& size ≠ 0 then
        let part := ((storeBytes (word >>> (8 * pos))).val.take 8).take size
        (out.take pos ++ part ++ out.drop (pos + size), pos + size)
      else (out, pos))

/-- `store`: the first `bytes.len()` bytes of `block`, written over `bytes`,
a whole block by one store and a shorter slice in parts of 8, 4, 2, and 1
bytes of the transmuted `u128`, each its low bytes `to_le_bytes` lays out
first. -/
def low.aarch64.aes_gcm.store (bytes : List U8) (block : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result (List U8) :=
  if bytes.length = 16 then ok (storeBytes block).val
  else ok (low.aarch64.aes_gcm.storeParts bytes.length block [8, 4, 2, 1] (bytes, 0)).1

/-- `KEEP`: sixteen ones then sixteen zeros. -/
def low.aarch64.aes_gcm.KEEP : List U8 := List.replicate 16 0xff#u8 ++ List.replicate 16 0#u8

/-- `lengths(aad, msg)`'s bytes: the bit lengths, big-endian, the AAD's
first, each `as u128 * 8` and the AAD's shifted left 64, wrapping. -/
def low.aarch64.aes_gcm.lengthsBytes (aad msg : Nat) : List U8 :=
  (core.num.U128.to_be_bytes
    ⟨(BitVec.ofNat 128 (aad * 8) <<< 64) ||| BitVec.ofNat 128 (msg * 8)⟩).val

/-- `short`'s loop over the message's chunks of up to 16 bytes, from the
counter `i`: the hash and the output so far. `i` is a `Nat`, where Rust's
`1u32..` panics on reaching `u32::MAX` with overflow checks and wraps
without them; `short_spec`'s bound of at most 31 chunks from `i = 1` keeps
both out of reach. -/
def low.aarch64.aes_gcm.short_loop (ENC : Bool) (round_keys : List core.core_arch.arm_shared.neon.uint8x16_t)
    (y0_ctr : Std.U32) (y0_words : core.core_arch.arm_shared.neon.uint32x4_t) :
    List (List U8) → Nat → low.aarch64.ghash.Aggregate → Result (low.aarch64.ghash.Aggregate × List U8)
  | [], _, ghash => ok (ghash, [])
  | chunk :: chunks, i, ghash => do
    let ctr : Std.U32 := ⟨y0_ctr.bv + BitVec.ofNat 32 i⟩
    -- `to_be` on a little-endian CPU: the word's bytes reversed.
    let be : Std.U32 := ⟨ctr.bv.extractLsb' 0 8 ++ ctr.bv.extractLsb' 8 8 ++ ctr.bv.extractLsb' 16 8 ++
      ctr.bv.extractLsb' 24 8⟩
    let counter ← vsetq_lane_u32 3#i32 be y0_words
    let c ← vreinterpretq_u8_u32 counter
    let keystream ← low.aarch64.aes_gcm.encrypt round_keys c
    let input ← low.aarch64.aes_gcm.load chunk
    let ghash ← if !ENC then ghash.add input else ok ghash
    let output ← veorq_u8 input keystream
    let out ← low.aarch64.aes_gcm.store chunk output
    let ghash ← if ENC then do
        let keep ← low.aarch64.aes_gcm.load ((low.aarch64.aes_gcm.KEEP.drop (16 - chunk.length)).take 16)
        let masked ← vandq_u8 output keep
        ghash.add masked
      else ok ghash
    let (ghash, rest) ← low.aarch64.aes_gcm.short_loop ENC round_keys y0_ctr y0_words chunks (i + 1) ghash
    ok (ghash, out ++ rest)

/-- `short`. Its block count is `usize` arithmetic in Rust, which cannot
wrap for slices that fit in memory. -/
def low.aarch64.aes_gcm.short (ENC : Bool) {ROUND_KEYS : Std.Usize}
    (round_keys : Std.Array (Std.Array U8 16#usize) ROUND_KEYS)
    (table : low.aarch64.ghash.PmullTable) (y0 : Std.Array U8 16#usize) (aad cipher_inout : Slice U8) :
    Result (Std.Array U8 16#usize × Slice U8) := do
  let blocks := (aad.length + 15) / 16 + (cipher_inout.length + 15) / 16 + 1
  let ghash ← low.aarch64.ghash.Aggregate.new table blocks
  let y0_block ← low.aarch64.aes_gcm.load y0.val
  let round_keys_v := round_keys.val.map (fun k => loadBytes k.val)
  let tag_mask ← low.aarch64.aes_gcm.encrypt round_keys_v y0_block
  let ghash ← (chunksUpTo 16 aad.val).foldlM (fun (g : low.aarch64.ghash.Aggregate) chunk => do
    let b ← low.aarch64.aes_gcm.load chunk
    g.add b) ghash
  -- `u32::from_be_bytes`: the first byte most significant.
  let y0_ctr : Std.U32 := ⟨y0.val[12]!.bv ++ y0.val[13]!.bv ++ y0.val[14]!.bv ++ y0.val[15]!.bv⟩
  let y0_words ← vreinterpretq_u32_u8 y0_block
  let (ghash, out) ← low.aarch64.aes_gcm.short_loop ENC round_keys_v y0_ctr y0_words
    (chunksUpTo 16 cipher_inout.val) 1 ghash
  let lb ← low.aarch64.aes_gcm.load (low.aarch64.aes_gcm.lengthsBytes aad.length cipher_inout.length)
  let ghash ← ghash.add lb
  let h ← ghash.finish
  let t ← veorq_u8 tag_mask h
  let tag ← low.aarch64.aes_gcm.store (List.replicate 16 0#u8) t
  if h1 : tag.length = 16 then
    if h2 : out.length ≤ Usize.max then ok (Std.Array.make 16#usize tag (by simpa using h1), Slice.from out h2)
    else fail .panic
  else fail .panic


/-! ## The stitched kernels

`stitched` passes the blocks to each kernel as a pointer and a count, which
Aeneas cannot follow, so the model passes the slice. Each kernel's Rust
wrapper is opaque: it returns the blocks, the tag, and the counter block it
writes back, and `Rind.Aarch64.S2nBignum` states s2n-bignum's theorem about
each of the eight it proves. aws-lc's AES-192 kernels, which no theorem
covers, are opaque too. -/

/-- The kernels' blocks written in place, tag, and counter block. -/
abbrev low.aarch64.aes_gcm.KernelOut := Slice (Std.Array U8 16#usize) × Std.Array U8 16#usize × Std.Array U8 16#usize

/-- `aes128_gcm_enc`'s wrapper. -/
opaque low.aarch64.aes128_gcm_enc.aes128_gcm_enc : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array (Std.Array U64 2#usize) 6#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes128_gcm_dec`'s wrapper. -/
opaque low.aarch64.aes128_gcm_dec.aes128_gcm_dec : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array (Std.Array U64 2#usize) 6#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes128_gcm_enc_alt`'s wrapper. -/
opaque low.aarch64.aes128_gcm_enc_alt.aes128_gcm_enc_alt : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes128_gcm_dec_alt`'s wrapper. -/
opaque low.aarch64.aes128_gcm_dec_alt.aes128_gcm_dec_alt : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 11#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes256_gcm_enc`'s wrapper. -/
opaque low.aarch64.aes256_gcm_enc.aes256_gcm_enc : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array (Std.Array U64 2#usize) 6#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes256_gcm_dec`'s wrapper. -/
opaque low.aarch64.aes256_gcm_dec.aes256_gcm_dec : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array (Std.Array U64 2#usize) 6#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes256_gcm_enc_alt`'s wrapper. -/
opaque low.aarch64.aes256_gcm_enc_alt.aes256_gcm_enc_alt : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- `aes256_gcm_dec_alt`'s wrapper. -/
opaque low.aarch64.aes256_gcm_dec_alt.aes256_gcm_dec_alt : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 15#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- rind's copy of aws-lc's `aesv8_gcm_8x_enc_192`, through `asm_call!`. -/
opaque low.aarch64.aes_gcm.aesv8_gcm_8x_enc_192 : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 13#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut
/-- rind's copy of aws-lc's `aesv8_gcm_8x_dec_192`, through `asm_call!`. -/
opaque low.aarch64.aes_gcm.aesv8_gcm_8x_dec_192 : Slice (Std.Array U8 16#usize) → Std.Array U8 16#usize →
  Std.Array U8 16#usize → Std.Array (Std.Array U8 16#usize) 13#usize → Std.Array (Std.Array U64 2#usize) 12#usize →
  Result low.aarch64.aes_gcm.KernelOut

/-- `low` in `stitched`: whether the blocks' address plus their length in
bytes is below 2^63, as s2n-bignum's `_alt` kernels' theorems require. The
model has no addresses, so this is opaque: the proofs learn it only from the
branch `stitched` takes on it, and so cover either result. -/
opaque low.aarch64.aes_gcm.KernelBuffersLow : Slice (Std.Array U8 16#usize) → Bool

/-- `stitched`: nothing for no blocks, else the kernel for the key's size,
`ENC`, and whether the table holds eight powers and the blocks lie below
2^63, on the first six entries of the table for the four-way kernels, and the
panic of `unreachable!` for an AES-192 key without eight powers. It returns
the tag, the counter block, and the blocks, in the order Aeneas returns
`&mut` arguments. -/
def low.aarch64.aes_gcm.stitched (ENC : Bool) (key : low.aarch64.aes.HwKey) (table : low.aarch64.ghash.PmullTable)
    (tag counter : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    Result (Std.Array U8 16#usize × Std.Array U8 16#usize × Slice (Std.Array U8 16#usize)) := do
  if blocks.length = 0 then ok (tag, counter, blocks)
  else
    let htable4 : Std.Array (Std.Array U64 2#usize) 6#usize := Std.Array.make 6#usize (table.htable.val.take 6) (by simp)
    let r ← match key, ENC, table.eight_way, low.aarch64.aes_gcm.KernelBuffersLow blocks with
      | .Aes128 k, true, some _, true =>
        low.aarch64.aes128_gcm_enc_alt.aes128_gcm_enc_alt blocks tag counter k.round_keys table.htable
      | .Aes128 k, false, some _, true =>
        low.aarch64.aes128_gcm_dec_alt.aes128_gcm_dec_alt blocks tag counter k.round_keys table.htable
      | .Aes128 k, true, _, _ => low.aarch64.aes128_gcm_enc.aes128_gcm_enc blocks tag counter k.round_keys htable4
      | .Aes128 k, false, _, _ => low.aarch64.aes128_gcm_dec.aes128_gcm_dec blocks tag counter k.round_keys htable4
      | .Aes256 k, true, some _, true =>
        low.aarch64.aes256_gcm_enc_alt.aes256_gcm_enc_alt blocks tag counter k.round_keys table.htable
      | .Aes256 k, false, some _, true =>
        low.aarch64.aes256_gcm_dec_alt.aes256_gcm_dec_alt blocks tag counter k.round_keys table.htable
      | .Aes256 k, true, _, _ => low.aarch64.aes256_gcm_enc.aes256_gcm_enc blocks tag counter k.round_keys htable4
      | .Aes256 k, false, _, _ => low.aarch64.aes256_gcm_dec.aes256_gcm_dec blocks tag counter k.round_keys htable4
      | .Aes192 k, true, some _, _ =>
        low.aarch64.aes_gcm.aesv8_gcm_8x_enc_192 blocks tag counter k.round_keys table.htable
      | .Aes192 k, false, some _, _ =>
        low.aarch64.aes_gcm.aesv8_gcm_8x_dec_192 blocks tag counter k.round_keys table.htable
      | .Aes192 _, _, none, _ => fail .panic
    ok (r.2.1, r.2.2, r.1)

end rind.aarch64.aes
