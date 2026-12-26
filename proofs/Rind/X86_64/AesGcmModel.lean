module
public import Aeneas
public import Rind.X86_64.Aes.AssemblyExternal
public import Rind.X86_64.AesOps.Funs
public import Rind.X86_64.Simd
public import Rind.X86_64.VaesInitBinding
public import Rind.GhashSpec
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
# rind's by-16 and composed AES-GCM

These load and store through raw pointers, `transmute` constants, split
slices with `as_chunks`, and zip iterators, which Aeneas cannot translate, so
the translation leaves them opaque and this file models them over
`Rind.X86_64.Simd`'s intrinsics. Their GHASH is the translated `Ghash` and
`Clmul`, and `Rind.X86_64.GhashModel`'s 512-bit steps. The composed path's
mutable chunk iterator uses translated CTR.
`admin/prove` fails unless these quotes are
still that Rust, so a change to it is a change to this model:

```rust
fn composed<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);

    let (nonce, ctr) = initial_counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    // The first counter block encrypts the tag.
    let mut ctr = u32::from_be_bytes(ctr.try_into().unwrap()).wrapping_add(1);

    let (chunks, remainder) = cipher_inout.as_chunks_mut::<128>();
    for group in chunks.chunks_mut(24) {
        if !ENC {
            ghash.add(group.as_flattened());
        }
        aes_ctr::apply(key, nonce, ctr, group.as_flattened_mut());
        if ENC {
            ghash.add(group.as_flattened());
        }
        ctr = ctr.wrapping_add(8 * group.len() as u32);
    }

    if !ENC {
        ghash.add(remainder);
    }
    aes_ctr::apply(key, nonce, ctr, remainder);
    if ENC {
        ghash.add(remainder);
    }
}

const BYTESWAP: __m128i = unsafe { mem::transmute(0x00010203_04050607_08090a0b_0c0d0e0fu128) };

const BYTESWAP_EPI64: __m128i =
    unsafe { mem::transmute(0x08090a0b_0c0d0e0f_00010203_04050607u128) };

pub(super) fn load_stored(block: &[u8; 16]) -> __m128i {
    // SAFETY: SSE2 is baseline and the array contains all 16 readable bytes.
    unsafe { _mm_loadu_si128(block.as_ptr().cast()) }
}

fn broadcast_block(block: &[u8; 16]) -> __m512i {
    // SAFETY: the caller's feature token enables AVX-512 and `block` is a
    // complete round key.
    unsafe { _mm512_broadcast_i32x4(_mm_loadu_si128(block.as_ptr().cast())) }
}

    pub(crate) fn round_keys_512(&self) -> RoundKeys512 {
        match self {
            Self::Aes128(AesKey128 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k],
                ..
            }) => RoundKeys512::Aes128([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
            ]),
            Self::Aes192(a192) => {
                let mut rks = [_mm512_setzero_si512(); 13];
                for (out, rk) in rks.iter_mut().zip(&a192.round_keys) {
                    *out = broadcast_block(rk);
                }
                RoundKeys512::Aes192(rks)
            }
            Self::Aes256(AesKey256 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o],
                ..
            }) => RoundKeys512::Aes256([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
                broadcast_block(l),
                broadcast_block(m),
                broadcast_block(n),
                broadcast_block(o),
            ]),
        }
    }

impl RoundKeys512 {
    pub(crate) fn split(&self) -> (__m512i, &[__m512i], __m512i) {
        match self {
            Self::Aes128(rks) => (rks[0], &rks[1..10], rks[10]),
            Self::Aes192(rks) => (rks[0], &rks[1..12], rks[12]),
            Self::Aes256(rks) => (rks[0], &rks[1..14], rks[14]),
        }
    }
}

fn _cipher_avx512<const ENC: bool>(
    key: &HwKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
    _feature_token: HaveAvx512ForAesGcm,
) {
    ghash.add(aad);

    let round_keys = key.round_keys_512();
    let (rk_first, rks, rk_last) = round_keys.split();

    let mut counter = Counter512::new(initial_counter);
    let (by16_iter, remainder) = cipher_inout.as_chunks_mut::<AVX512_MINIMUM_CIPHER_LEN>();

    let ghash_avx512 = match ghash.table {
        GhashTable::Avx512(ghash_avx512) => ghash_avx512,
        _ => unreachable!("cipher calls this only with an AVX-512 GHASH table"),
    };

    let mut current = _mm_shuffle_epi8(load_stored(&ghash.current), BYTESWAP);
    for blocks in by16_iter {
        // prefetch to avoid any stall later
        super::cpu::prefetch(blocks, 256);

        let c0123 = counter.next4();
        let c4567 = counter.next4();
        let c89ab = counter.next4();
        let ccdef = counter.next4();

        let mut c0123 = _mm512_xor_epi32(c0123, rk_first);
        let mut c4567 = _mm512_xor_epi32(c4567, rk_first);
        let mut c89ab = _mm512_xor_epi32(c89ab, rk_first);
        let mut ccdef = _mm512_xor_epi32(ccdef, rk_first);

        for rk in rks {
            c0123 = _mm512_aesenc_epi128(c0123, *rk);
            c4567 = _mm512_aesenc_epi128(c4567, *rk);
            c89ab = _mm512_aesenc_epi128(c89ab, *rk);
            ccdef = _mm512_aesenc_epi128(ccdef, *rk);
        }

        let c0123 = _mm512_aesenclast_epi128(c0123, rk_last);
        let c4567 = _mm512_aesenclast_epi128(c4567, rk_last);
        let c89ab = _mm512_aesenclast_epi128(c89ab, rk_last);
        let ccdef = _mm512_aesenclast_epi128(ccdef, rk_last);

        // SAFETY: `blocks` is 256 bytes due to `as_chunks_mut`
        let (p0123, p4567, p89ab, pcdef) = unsafe {
            (
                _mm512_loadu_si512(blocks.as_ptr().add(0).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(64).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(128).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(192).cast()),
            )
        };

        let c0123 = _mm512_xor_epi32(c0123, p0123);
        let c4567 = _mm512_xor_epi32(c4567, p4567);
        let c89ab = _mm512_xor_epi32(c89ab, p89ab);
        let ccdef = _mm512_xor_epi32(ccdef, pcdef);

        // SAFETY: `blocks` is 256 bytes and writable due to `as_chunks_mut`
        unsafe {
            _mm512_storeu_si512(blocks.as_mut_ptr().add(0).cast(), c0123);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(64).cast(), c4567);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(128).cast(), c89ab);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(192).cast(), ccdef);
        }

        let (a0123, a4567, a89ab, acdef) = if ENC {
            (c0123, c4567, c89ab, ccdef)
        } else {
            (p0123, p4567, p89ab, pcdef)
        };

        let a0123 = _mm512_shuffle_epi8(a0123, BYTESWAP_512);
        let a4567 = _mm512_shuffle_epi8(a4567, BYTESWAP_512);
        let a89ab = _mm512_shuffle_epi8(a89ab, BYTESWAP_512);
        let acdef = _mm512_shuffle_epi8(acdef, BYTESWAP_512);

        let c0___ = _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current);
        let a0123 = _mm512_xor_epi64(a0123, c0___);

        current = ghash::_mul16(ghash_avx512, a0123, a4567, a89ab, acdef);
    }

    if remainder.is_empty() {
        ghash.current = store(_mm_shuffle_epi8(current, BYTESWAP));
        return;
    }

    // The tail, under 256 bytes, in one pass of four vectors masked to its
    // length. AES is latency-bound here, so the unused vectors cost little.
    let mut ks = [
        counter.next4(),
        counter.next4(),
        counter.next4(),
        counter.next4(),
    ];
    for k in &mut ks {
        *k = _mm512_xor_epi32(*k, rk_first);
    }
    for rk in rks {
        for k in &mut ks {
            *k = _mm512_aesenc_epi128(*k, *rk);
        }
    }

    let mut tail = [_mm512_setzero_si512(); 4];
    for ((t, k), chunk) in tail.iter_mut().zip(ks).zip(remainder.chunks_mut(64)) {
        // The first `chunk.len()` bytes, at least one.
        let mask = u64::MAX >> (64 - chunk.len());
        // SAFETY: the mask covers `chunk`, and masked-off bytes are not read
        let p = unsafe { _mm512_maskz_loadu_epi8(mask, chunk.as_ptr().cast()) };
        let c = _mm512_xor_epi32(
            _mm512_maskz_mov_epi8(mask, _mm512_aesenclast_epi128(k, rk_last)),
            p,
        );
        // SAFETY: the mask covers `chunk`, and masked-off bytes are not written
        unsafe { _mm512_mask_storeu_epi8(chunk.as_mut_ptr().cast(), mask, c) };
        *t = _mm512_shuffle_epi8(if ENC { c } else { p }, BYTESWAP_512);
    }
    current = ghash::_mul_tail(ghash_avx512, current, tail, remainder.len());
    ghash.current = store(_mm_shuffle_epi8(current, BYTESWAP));
}

impl Counter512 {
    #[inline]
    #[target_feature(enable = "ssse3,avx512f")]
    fn new(bytes: &[u8; 16]) -> Self {
        let y0 = u128::from_le_bytes(*bytes);
        let y0 = _mm_set_epi64x((y0 >> 64) as i64, y0 as i64);
        let y0 = _mm512_broadcast_i32x4(_mm_shuffle_epi8(y0, BYTESWAP_EPI64));
        // From one, since the first counter block encrypts the tag.
        Self(_mm512_add_epi32(y0, COUNTER_512_1234))
    }

    #[target_feature(enable = "sse3,ssse3,avx,avx2,avx512f,avx512bw")]
    #[must_use]
    #[inline]
    fn next4(&mut self) -> __m512i {
        let r = _mm512_shuffle_epi8(self.0, BYTESWAP_512_EPI64);
        // 32-bit lanes, so each counter wraps within its last four bytes, as
        // GCM's from any IV must.
        self.0 = _mm512_add_epi32(self.0, COUNTER_512_4);
        r
    }
}

const COUNTER_512_1234: __m512i = unsafe {
    mem::transmute([
        0u8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
    ])
};

const COUNTER_512_4: __m512i = unsafe {
    mem::transmute([
        0u8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
    ])
};

const BYTESWAP_512: __m512i = unsafe {
    mem::transmute([
        15u8, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, //
        31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, //
        47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, //
        63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, //
    ])
};

const BYTESWAP_512_EPI64: __m512i = unsafe {
    mem::transmute([
        7, 6, 5, 4, 3, 2, 1, 0, 15u8, 14, 13, 12, 11, 10, 9, 8, //
        23, 22, 21, 20, 19, 18, 17, 16, 31, 30, 29, 28, 27, 26, 25, 24, //
        39, 38, 37, 36, 35, 34, 33, 32, 47, 46, 45, 44, 43, 42, 41, 40, //
        55, 54, 53, 52, 51, 50, 49, 48, 63, 62, 61, 60, 59, 58, 57, 56,
    ])
};

    pub(crate) fn cipher<const ENC: bool>(
        &self,
        key: &HwKey,
        y0: &[u8; 16],
        ghash: &mut Ghash<'_>,
        inout: &mut [u8],
    ) {
        // The AVX2 kernels take only whole blocks, so a partial last one is
        // done here; the AVX-512 kernels mask it.
        let bulk = match self.width {
            Width::Avx2(_) => inout.len() & !15,
            Width::Avx512(_) => inout.len(),
        };
        let (bulk, partial) = inout.split_at_mut(bulk);
        let mut state = State([add_to_counter(y0, 1), ghash.current]);

        if !bulk.is_empty() {
            // SAFETY: `inout` is `len` readable and writable bytes, which the
            // kernels support in place, `aes_key` is an `AES_KEY` of a
            // `key.key_len()`-byte key, whose last round key the kernels find
            // from that length, and the token proves the CPU has the kernel's
            // features. `len` is a multiple of 16 for the AVX2 kernels.
            unsafe {
                match (self.width, ENC) {
                    (Width::Avx2(_), true) => update_enc_avx2(bulk, key, &mut state, &self.htable),
                    (Width::Avx2(_), false) => update_dec_avx2(bulk, key, &mut state, &self.htable),
                    (Width::Avx512(_), true) => {
                        update_enc_avx512(bulk, key, &mut state, &self.htable)
                    }
                    (Width::Avx512(_), false) => {
                        update_dec_avx512(bulk, key, &mut state, &self.htable)
                    }
                }
            }
            ghash.current = state.0[1];
        }

        if !partial.is_empty() {
            // The kernel took `bulk.len() / 16` counter blocks, modulo 2^32
            // as GCM increments them. The first is read back from `state`:
            // carried across the call in a register instead, it cost a
            // 1350-byte seal 1.5% on Arrow Lake.
            let ivec = &state.0[0];
            let keystream = key.encrypt_block(&add_to_counter(ivec, (bulk.len() / 16) as u32));
            if !ENC {
                ghash.add(partial);
            }
            for (b, k) in partial.iter_mut().zip(keystream) {
                *b ^= k;
            }
            if ENC {
                ghash.add(partial);
            }
        }
    }

unsafe fn update_enc_avx2(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_enc_update_vaes_avx2(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

unsafe fn update_dec_avx2(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_dec_update_vaes_avx2(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

unsafe fn update_enc_avx512(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_enc_update_vaes_avx512(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

unsafe fn update_dec_avx512(inout: &mut [u8], key: &HwKey, state: &mut State, htable: &Htable) {
    // SAFETY: The caller guarantees the update kernel's CPU features
    // and block count. The slice permits in-place updates.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_gcm_dec_update_vaes_avx512(
            inout.as_mut_ptr(), key.key_len(), inout.len(), key.as_aes_key(), state, htable,
        ))
    }
}

struct State([[u8; 16]; 2]);

fn add_to_counter(block: &[u8; 16], n: u32) -> [u8; 16] {
    let [.., a, b, c, d] = *block;
    let ctr = u32::from_be_bytes([a, b, c, d]).wrapping_add(n);
    let mut out = [0u8; 16];
    // SAFETY: every x86_64 CPU has SSE2, and `block` and `out` are 16
    // readable and writable bytes. One vector store, so the kernel's 16-byte
    // load of it is forwarded.
    unsafe {
        let v = _mm_and_si128(
            _mm_loadu_si128(block.as_ptr().cast()),
            _mm_set_epi32(0, -1, -1, -1),
        );
        let ctr = _mm_slli_si128(_mm_cvtsi32_si128(i32::from_le_bytes(ctr.to_be_bytes())), 12);
        _mm_storeu_si128(out.as_mut_ptr().cast(), _mm_or_si128(v, ctr));
    }
    out
}

```

The model departs from the Rust in these ways, and adds no axiom:

- A load of 16 bytes, `_mm_loadu_si128` or `_mm_lddqu_si128`, is the vector
  of its bytes, the first lowest, and `_mm_storeu_si128` and `store` write the
  vector's bytes the same way: `Rind.Lanes`'s `loadBytes` and `storeBytes`.
- `as_chunks` and `as_chunks_mut` split a slice into its whole chunks and the
  rest; a loop over the chunks, or over zipped iterators, is a recursion.
- `ghash::load_partial` is the zero-padded block, as `Rind.X86_64.PartialBlock`
  proves of its translation, and `prefetch`, which changes no state, is left
  out.
- `_cipher_avx512`'s four vectors of a chunk and of the tail are computed one
  after another, each through all its rounds.
- A load of 64 bytes, `_mm512_loadu_si512`, is the vector of the four 16-byte
  loads in its lanes, lane 0 first (`loadBytes512`), and `_mm512_storeu_si512`
  writes the lanes' bytes the same way (`bytes512`). `_mm512_maskz_loadu_epi8`
  under a mask of a chunk's first bytes loads the chunk zero-padded to 64
  bytes, and `_mm512_mask_storeu_epi8` under it writes the first bytes of the
  vector's.
- `Counter512::new` moves its argument through an integer, whose halves
  `_mm_set_epi64x` puts back where `loadBytes` has them. The model keeps the
  halves.
- `round_keys_512` and `RoundKeys512::split` are `round_keys`' first, middle,
  and last keys, each broadcast to every lane, which is what they compute.
- The two assembly initializers take high-first words. `VaesKey` relates
  their outputs to the translated constructor, including the four blocks
  AVX2 leaves untouched, and `decoded_powers_eq` relates the generated table
  accessor to `GhashModel`'s view.
- In `VaesKernel::cipher`, the four `asm_call!`s are one opaque `update`, which
  takes and returns the counter and accumulator as memory-order values and
  `State` as a tuple; `add_to_counter` is `addToCounter` (reverse
  the bytes, `inc32`, reverse back); and `key.encrypt_block` is
  `aes_gcm.encrypt` over `round_keys`.
-/

namespace rind.x86_64.aes

open rind.vale rind.simd

/-- One complete, possibly unaligned round key. -/
def low.x86_64.aes.load_stored (block : Std.Array U8 16#usize) : Result core.core_arch.x86.__m128i :=
  ok (decodeKeyBlock block)

/-- `ghash::load_partial`: fewer than 16 bytes, zero-padded to a block. -/
def low.x86_64.ghash.loadPadded (bytes : List U8) : core.core_arch.x86.__m128i :=
  loadBytes (bytes ++ List.replicate (16 - bytes.length) 0#u8)

/-- `Ghash::add` of bytes held as a list. -/
def _root_.rind.x86_64.low.x86_64.ghash.Ghash.addBytes (self : low.x86_64.ghash.Ghash) (bytes : List U8) :
    Result low.x86_64.ghash.Ghash :=
  if h : bytes.length ≤ Usize.max then self.add (Slice.from bytes h) else fail .panic

/-- Forget only the slice bound in the translated round-key split. -/
def readKeys (key : low.x86_64.aes.HwKey) : Result (Quad32 × List Quad32 × Quad32) := do
  let (first, middle, last) ← key.round_keys
  ok (decodeKeyBlock first, middle.val.map decodeKeyBlock, decodeKeyBlock last)

/-- The list view used by the AES round proofs. -/
def _root_.rind.x86_64.low.x86_64.aes.HwKey.splitKeys (key : low.x86_64.aes.HwKey) :
    Quad32 × List Quad32 × Quad32 :=
  let ks := vgSchedule key
  let n := vgCtrRounds key
  (ks[0]!, (ks.drop 1).take (n - 1), ks[n]!)

theorem readKeys_eq (key : low.x86_64.aes.HwKey) : readKeys key = ok key.splitKeys := by
  have idx {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (i : Usize) (hi : i.val < n.val) :
      a.index_usize i = ok a.val[i.val]! := by
    have h := Array.index_usize_spec a i (by simpa using hi)
    rw [getElem!_pos a.val i.val (by simpa using hi)]
    revert h; cases a.index_usize i <;> simp_all
  cases key with
  | Aes128 a =>
    have h0 := idx a.round_keys 0#usize (by decide)
    have h10 := idx a.round_keys 10#usize (by decide)
    simp [readKeys, low.x86_64.aes.HwKey.round_keys, low.x86_64.aes.HwKey.splitKeys,
      vgSchedule, vgCtrRounds, h0, h10, core.array.Array.index,
      core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, Array.val_to_slice, List.slice]
  | Aes192 a =>
    have h0 := idx a.round_keys 0#usize (by decide)
    have h12 := idx a.round_keys 12#usize (by decide)
    simp [readKeys, low.x86_64.aes.HwKey.round_keys, low.x86_64.aes.HwKey.splitKeys,
      vgSchedule, vgCtrRounds, h0, h12, core.array.Array.index,
      core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, Array.val_to_slice, List.slice]
  | Aes256 a =>
    have h0 := idx a.round_keys 0#usize (by decide)
    have h14 := idx a.round_keys 14#usize (by decide)
    simp [readKeys, low.x86_64.aes.HwKey.round_keys, low.x86_64.aes.HwKey.splitKeys,
      vgSchedule, vgCtrRounds, h0, h14, core.array.Array.index,
      core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.index,
      Slice.length, Array.val_to_slice, List.slice]

/-- `aes_gcm::BYTESWAP`. -/
def low.x86_64.aes_gcm.BYTESWAP : Result core.core_arch.x86.__m128i :=
  ok 0x00010203_04050607_08090a0b_0c0d0e0f#128

/-- `aes_gcm::BYTESWAP_EPI64`. -/
def low.x86_64.aes_gcm.BYTESWAP_EPI64 : Result core.core_arch.x86.__m128i :=
  ok 0x08090a0b_0c0d0e0f_00010203_04050607#128

/-- AES of one block: the first round key XORed, `AESENC` with each of
`rks`, and `AESENCLAST` with the last. -/
def low.x86_64.aes_gcm.encrypt (c rk_first : core.core_arch.x86.__m128i)
    (rks : List core.core_arch.x86.__m128i) (rk_last : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := do
  let c ← core.core_arch.x86.sse2._mm_xor_si128 c rk_first
  let c ← rks.foldlM core.core_arch.x86.aes._mm_aesenc_si128 c
  core.core_arch.x86.aes._mm_aesenclast_si128 c rk_last

/-- A vector's bytes, as `_mm_storeu_si128` writes them. -/
def low.x86_64.aes_gcm.bytes (v : core.core_arch.x86.__m128i) : List U8 := (storeBytes v).val

/-- Each group and the final remainder hash the ciphertext. The leaf
is the translated CTR dispatch, including its partial-block handling. -/
def low.x86_64.aes_gcm.composed_run (ENC : Bool) (key : low.x86_64.aes.AesKey)
    (nonce : Std.Array U8 12#usize) (ctr : U32) (ghash : low.x86_64.ghash.Ghash)
    (bytes : List U8) : Result (low.x86_64.ghash.Ghash × List U8) := do
  if h : bytes.length ≤ Usize.max then
    let ghash ← if ENC then ok ghash else ghash.addBytes bytes
    let out ← low.x86_64.aes_ctr.apply key nonce ctr (Slice.from bytes h)
    let ghash ← if ENC then ghash.add out else ok ghash
    ok (ghash, out.val)
  else fail .panic

/-- The iterator groups up to 24 whole 128-byte chunks. Its last
group can be shorter. Each chunk consumes eight counter values. -/
def low.x86_64.aes_gcm.composed_groups (ENC : Bool) (key : low.x86_64.aes.AesKey)
    (nonce : Std.Array U8 12#usize) (rest : List U8) :
    List (List (List U8)) → U32 → low.x86_64.ghash.Ghash → Result (low.x86_64.ghash.Ghash × List U8)
  | [], ctr, ghash => low.x86_64.aes_gcm.composed_run ENC key nonce ctr ghash rest
  | group :: groups, ctr, ghash => do
    let (ghash, out) ← low.x86_64.aes_gcm.composed_run ENC key nonce ctr ghash group.flatten
    let step : U32 ← 8#u32 * (@UScalar.mk .U32 (BitVec.ofNat 32 group.length))
    let ctr := core.num.U32.wrapping_add ctr step
    let (ghash, tail) ← low.x86_64.aes_gcm.composed_groups ENC key nonce rest groups ctr ghash
    ok (ghash, out ++ tail)

/-- `composed` reserves the initial counter for the tag, and hashes AAD
separately from the groups and the final sub-128-byte remainder. -/
def low.x86_64.aes_gcm.composed (ENC : Bool) (key : low.x86_64.aes.AesKey)
    (ghash : low.x86_64.ghash.Ghash) (initial_counter : Std.Array U8 16#usize)
    (aad cipher_inout : Slice U8) : Result (low.x86_64.ghash.Ghash × Slice U8) := do
  let ghash ← ghash.add aad
  let nonce : Std.Array U8 12#usize := Std.Array.from (initial_counter.val.take 12) (by simp)
  let word : Std.Array U8 4#usize := Std.Array.from (initial_counter.val.drop 12) (by simp)
  let ctr := core.num.U32.wrapping_add (core.num.U32.from_be_bytes word) 1#u32
  let groups := chunksUpTo 24 (chunksOf 128 cipher_inout.val)
  let rest := chunksRest 128 cipher_inout.val
  let (ghash, out) ← low.x86_64.aes_gcm.composed_groups ENC key nonce rest groups ctr ghash
  if h : out.length ≤ Usize.max then ok (ghash, Slice.from out h) else fail .panic

/-- `HwKey::round_keys_512` split by `RoundKeys512::split`: `round_keys`' keys,
each broadcast to every lane. -/
def _root_.rind.x86_64.low.x86_64.aes.HwKey.round_keys_512 (key : low.x86_64.aes.HwKey) :
    Result (core.core_arch.x86.__m512i × List core.core_arch.x86.__m512i × core.core_arch.x86.__m512i) := do
  let (f, rks, l) ← readKeys key
  let f ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 f
  let rks ← rks.mapM core.core_arch.x86.avx512f._mm512_broadcast_i32x4
  let l ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 l
  ok (f, rks, l)

/-- `aes_gcm::COUNTER_512_4`: 4 in each lane's counter word. -/
def low.x86_64.aes_gcm.COUNTER_512_4 : Result core.core_arch.x86.__m512i :=
  ok 0x00000000000000040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000#512

/-- `aes_gcm::BYTESWAP_512`. -/
def low.x86_64.aes_gcm.BYTESWAP_512 : Result core.core_arch.x86.__m512i :=
  ok 0x303132333435363738393a3b3c3d3e3f202122232425262728292a2b2c2d2e2f101112131415161718191a1b1c1d1e1f000102030405060708090a0b0c0d0e0f#512

/-- `aes_gcm::BYTESWAP_512_EPI64`. -/
def low.x86_64.aes_gcm.BYTESWAP_512_EPI64 : Result core.core_arch.x86.__m512i :=
  ok 0x38393a3b3c3d3e3f303132333435363728292a2b2c2d2e2f202122232425262718191a1b1c1d1e1f101112131415161708090a0b0c0d0e0f0001020304050607#512

/-- `aes_gcm::COUNTER_512_1234`: 1, 2, 3 and 4 in the lanes' counter words. -/
def low.x86_64.aes_gcm.COUNTER_512_1234 : Result core.core_arch.x86.__m512i :=
  ok 0x00000000000000040000000000000000000000000000000300000000000000000000000000000002000000000000000000000000000000010000000000000000#512

/-- `Counter512::new`: the four counters after `bytes`, each with its 64-bit
halves byte-swapped, lane 0 first. -/
def low.x86_64.aes_gcm.Counter512.new (bytes : Std.Array U8 16#usize) :
    Result core.core_arch.x86.__m512i := do
  let y0 := loadBytes bytes.val
  let y0 ← core.core_arch.x86.sse2._mm_set_epi64x ⟨y0.extractLsb' 64 64⟩ ⟨y0.extractLsb' 0 64⟩
  let s ← low.x86_64.aes_gcm.BYTESWAP_EPI64
  let y0 ← core.core_arch.x86.ssse3._mm_shuffle_epi8 y0 s
  let y0 ← core.core_arch.x86.avx512f._mm512_broadcast_i32x4 y0
  let c ← low.x86_64.aes_gcm.COUNTER_512_1234
  core.core_arch.x86.avx512f._mm512_add_epi32 y0 c

/-- `Counter512::next4`: four counter blocks, and the counters after them. -/
def low.x86_64.aes_gcm.Counter512.next4 (self : core.core_arch.x86.__m512i) :
    Result (core.core_arch.x86.__m512i × core.core_arch.x86.__m512i) := do
  let s ← low.x86_64.aes_gcm.BYTESWAP_512_EPI64
  let r ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 self s
  let four ← low.x86_64.aes_gcm.COUNTER_512_4
  let c ← core.core_arch.x86.avx512f._mm512_add_epi32 self four
  ok (r, c)

/-- `_cipher_avx512`'s AES of a vector before its last round: the first round
key XORed, then `VAESENC` with each of `rks`. -/
def low.x86_64.aes_gcm.rounds512 (c rk_first : core.core_arch.x86.__m512i)
    (rks : List core.core_arch.x86.__m512i) : Result core.core_arch.x86.__m512i := do
  let c ← core.core_arch.x86.avx512f._mm512_xor_epi32 c rk_first
  rks.foldlM core.core_arch.x86.vaes._mm512_aesenc_epi128 c

/-- `_cipher_avx512`'s AES of a vector: `rounds512`, then `VAESENCLAST`. -/
def low.x86_64.aes_gcm.encrypt512 (c rk_first : core.core_arch.x86.__m512i)
    (rks : List core.core_arch.x86.__m512i) (rk_last : core.core_arch.x86.__m512i) :
    Result core.core_arch.x86.__m512i := do
  let c ← low.x86_64.aes_gcm.rounds512 c rk_first rks
  core.core_arch.x86.vaes._mm512_aesenclast_epi128 c rk_last

/-- `_cipher_avx512`'s loop over the 256-byte chunks: the counter and hash
after them, and their output. -/
def low.x86_64.aes_gcm.by16_loop (ENC : Bool) (table : low.x86_64.ghash.GhashTableAvx512)
    (rk_first : core.core_arch.x86.__m512i) (rks : List core.core_arch.x86.__m512i)
    (rk_last : core.core_arch.x86.__m512i) :
    List (List U8) → core.core_arch.x86.__m512i → core.core_arch.x86.__m128i →
    Result (core.core_arch.x86.__m512i × core.core_arch.x86.__m128i × List U8)
  | [], counter, current => ok (counter, current, [])
  | blocks :: chunks, counter, current => do
    let (c0123, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (c4567, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (c89ab, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (ccdef, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let k0123 ← low.x86_64.aes_gcm.encrypt512 c0123 rk_first rks rk_last
    let k4567 ← low.x86_64.aes_gcm.encrypt512 c4567 rk_first rks rk_last
    let k89ab ← low.x86_64.aes_gcm.encrypt512 c89ab rk_first rks rk_last
    let kcdef ← low.x86_64.aes_gcm.encrypt512 ccdef rk_first rks rk_last
    let ps := (chunksOf 64 blocks).map loadBytes512
    let c0123 ← core.core_arch.x86.avx512f._mm512_xor_epi32 k0123 ps[0]!
    let c4567 ← core.core_arch.x86.avx512f._mm512_xor_epi32 k4567 ps[1]!
    let c89ab ← core.core_arch.x86.avx512f._mm512_xor_epi32 k89ab ps[2]!
    let ccdef ← core.core_arch.x86.avx512f._mm512_xor_epi32 kcdef ps[3]!
    let cs := [c0123, c4567, c89ab, ccdef]
    let s ← low.x86_64.aes_gcm.BYTESWAP_512
    let current ← low.x86_64.ghash.hash16 table s (if ENC then cs else ps) current
    let (counter, current, out) ←
      low.x86_64.aes_gcm.by16_loop ENC table rk_first rks rk_last chunks counter current
    ok (counter, current, cs.flatMap bytes512 ++ out)

/-- `_cipher_avx512`'s loop over the tail's chunks of up to 64 bytes, each
zipped with its counters' AES before the last round: the vectors it hashes,
and its output. -/
def low.x86_64.aes_gcm.by16_tail_loop (ENC : Bool) (rk_last : core.core_arch.x86.__m512i) :
    List core.core_arch.x86.__m512i → List (List U8) → Result (List core.core_arch.x86.__m512i × List U8)
  | k :: ks, chunk :: chunks => do
    let mask : Std.U64 := ⟨BitVec.allOnes 64 >>> (64 - chunk.length)⟩
    let p := loadBytes512 (chunk ++ List.replicate (64 - chunk.length) 0#u8)
    let e ← core.core_arch.x86.vaes._mm512_aesenclast_epi128 k rk_last
    let e ← core.core_arch.x86.avx512bw._mm512_maskz_mov_epi8 mask e
    let c ← core.core_arch.x86.avx512f._mm512_xor_epi32 e p
    let s ← low.x86_64.aes_gcm.BYTESWAP_512
    let t ← core.core_arch.x86.avx512bw._mm512_shuffle_epi8 (if ENC then c else p) s
    let (ts, out) ← low.x86_64.aes_gcm.by16_tail_loop ENC rk_last ks chunks
    ok (t :: ts, (bytes512 c).take chunk.length ++ out)
  | _, _ => ok ([], [])

/-- `_cipher_avx512`. -/
def low.x86_64.aes_gcm._cipher_avx512 (ENC : Bool) (key : low.x86_64.aes.HwKey)
    (ghash : low.x86_64.ghash.Ghash) (initial_counter : Std.Array U8 16#usize) (aad cipher_inout : Slice U8)
    (_feature_token : low.x86_64.cpu.HaveAvx512ForAesGcm) : Result (low.x86_64.ghash.Ghash × Slice U8) := do
  let ghash ← ghash.add aad
  let (rk_first, rks, rk_last) ← low.x86_64.aes.HwKey.round_keys_512 key
  let counter ← low.x86_64.aes_gcm.Counter512.new initial_counter
  let table ← match ghash.table with
    | .Avx512 table => ok table
    | _ => fail .panic
  let s ← low.x86_64.aes_gcm.BYTESWAP
  let current ← core.core_arch.x86.ssse3._mm_shuffle_epi8 (loadBytes ghash.current.val) s
  let (counter, current, head) ← low.x86_64.aes_gcm.by16_loop ENC table rk_first rks rk_last
    (chunksOf 256 cipher_inout.val) counter current
  let rest := chunksRest 256 cipher_inout.val
  let (current, out) ← if rest.isEmpty then ok (current, head) else do
    let (k0, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (k1, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (k2, counter) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let (k3, _) ← low.x86_64.aes_gcm.Counter512.next4 counter
    let ks ← [k0, k1, k2, k3].mapM fun k => low.x86_64.aes_gcm.rounds512 k rk_first rks
    let (ts, tail_out) ← low.x86_64.aes_gcm.by16_tail_loop ENC rk_last ks (chunksUpTo 64 rest)
    let hashed ← low.x86_64.ghash._mul_tail table current (ts ++ List.replicate (4 - ts.length) 0) rest.length
    ok (hashed, head ++ tail_out)
  let current ← core.core_arch.x86.ssse3._mm_shuffle_epi8 current s
  if h : out.length ≤ Usize.max then ok ({ ghash with current := storeBytes current }, Slice.from out h)
  else fail .panic

/-! The VAES wrapper and its assembly boundary. -/

/-- The four naked calls selected by width and direction. Both counter and
accumulator are passed in memory byte order. The results include the counter
read back from the same state, the new accumulator, and the in-place data. -/
opaque _root_.rind.x86_64.low.x86_64.aes_gcm_vaes.VaesKernel.update
    (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel) (key : low.x86_64.aes.HwKey)
    (counter xi : BitVec 128) (bulk : List U8) : Result (BitVec 128 × BitVec 128 × List U8)

/-- The first twelve bytes are unchanged and `n` is added modulo 2³² to the
last four bytes, interpreted as a big-endian word. The Rust cast to `u32`
and the wrapping addition have the same modulus. -/
def low.x86_64.aes_gcm_vaes.addToCounter (block : BitVec 128) (n : Nat) : BitVec 128 :=
  rind.vale.reverseBytesQuad32 (rind.vale.inc32 (rind.vale.reverseBytesQuad32 block) n)

/-- The AES-CTR continuation for the bytes left by the AVX2 update. -/
def _root_.rind.x86_64.low.x86_64.aes_gcm_vaes.VaesKernel.tail (key : low.x86_64.aes.HwKey) (counter : BitVec 128)
    (restBytes : List U8) : Result (List U8) := do
  let (first, rounds, last) ← readKeys key
  let mask ← low.x86_64.aes_gcm.encrypt counter first rounds last
  ok (restBytes.zipWith (fun b k => ⟨b.bv ^^^ k.bv⟩) (low.x86_64.aes_gcm.bytes mask))

/-- The AVX2 kernel consumes only whole blocks, and the AVX-512 kernel
also consumes the remaining bytes. -/
def _root_.rind.x86_64.low.x86_64.aes_gcm_vaes.VaesKernel.bulkLen (kernel : low.x86_64.aes_gcm_vaes.VaesKernel) (len : Nat) : Nat :=
  match kernel.width with
  | .Avx2 _ => 16 * (len / 16)
  | .Avx512 _ => len

/-- `VaesKernel::cipher`, leaving only the naked update opaque. -/
def _root_.rind.x86_64.low.x86_64.aes_gcm_vaes.VaesKernel.cipher
    (ENC : Bool) (kernel : low.x86_64.aes_gcm_vaes.VaesKernel) (key : low.x86_64.aes.HwKey)
    (y0 : Std.Array U8 16#usize) (ghash : low.x86_64.ghash.Ghash) (inout : Slice U8) :
    Result (low.x86_64.ghash.Ghash × Slice U8) := do
  let len := kernel.bulkLen inout.length
  let bulk := inout.val.take len
  let restBytes := inout.val.drop len
  let ctr := low.x86_64.aes_gcm_vaes.addToCounter (loadBytes y0.val) 1
  let updated : Result (BitVec 128 × BitVec 128 × List U8) := if bulk.isEmpty then
      ok (ctr, loadBytes ghash.current.val, [])
    else
      kernel.update ENC key ctr (loadBytes ghash.current.val) bulk
  let (ivec, xi, head) ← updated
  let g : low.x86_64.ghash.Ghash := { ghash with current := storeBytes xi }
  let finished : Result (low.x86_64.ghash.Ghash × List U8) := if restBytes.isEmpty then ok (g, head) else do
    let suffix ← low.x86_64.aes_gcm_vaes.VaesKernel.tail key
      (low.x86_64.aes_gcm_vaes.addToCounter ivec (bulk.length / 16)) restBytes
    let next ← g.addBytes (if ENC then suffix else restBytes)
    ok (next, head ++ suffix)
  let (final, out) ← finished
  if h : out.length ≤ Usize.max then ok (final, Slice.from out h) else fail .panic

end rind.x86_64.aes
