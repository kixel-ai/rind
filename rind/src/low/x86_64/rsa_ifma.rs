// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! RSA's public operation and its CRT on CPUs with AVX-512 IFMA, by
//! pyca/verified-garbage's routines, which `admin/import-vg` imports.
//!
//! The public operation runs radix-2^52 almost-Montgomery products on
//! AVX-512 IFMA for 2048-, 3072-, and 4096-bit moduli with `e = 65537`, and
//! 64-bit Montgomery products on BMI2 and ADX for the rest, which rind
//! leaves to its own code: VG's measured slower at 2056 bits. The CRT runs the
//! exponentiations modulo `p` and `q` at once on IFMA for 2048-, 3072-, and
//! 4096-bit keys of balanced primes, by a fixed window of 4 or 5 bits whose
//! table entry is gathered by masking every entry, in its form for two
//! 512-bit multipliers on CPUs with AVX512_FP16, as VG's own dispatch picks,
//! and for 2048-bit keys on Zen 5's Granite Ridge die too, where it measured
//! faster (`IfmaCrt::takes_512`).
//!
//! VG proves each correct and constant time in Lean, over its own models of
//! the instructions, which `admin/prove vg` cosimulates: the public operation by
//! `checked_correct` in `Proof/Variants/RsaPublicPrecomputed/X86_64/Ifma.lean`
//! against `pdChkContract`, the CRT by `codeP_inlined` in
//! `Proof/Variants/RsaPrivateCrt/X86_64/Ifma.lean` against `crtContractP`.
//! These are VG's internal functions, which its own padding schemes call, so
//! their contracts are in VG's proofs rather than its trusted `Spec`; the
//! `# Safety` items below restate them.

use super::cpu::HaveAvx512ForRsa;
use super::vg;
use crate::low;

/// Proof that the CPU runs VG's AVX-512 IFMA public operation for a key.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RsaIfma(HaveAvx512ForRsa);

/// A private key's values for VG's CRT, which its contract requires be
/// exactly what `vg_rsa_private_precompute` writes for `n`, `p`, and `q`,
/// so only this computes them, from `n`, `p`, and `q`, which it keeps.
///
/// It holds no `Option` or CPU token, so that all-zero bytes, which its drop
/// leaves, are a valid value: one for no key, which [`IfmaCrt::runs`]
/// refuses.
pub(crate) struct IfmaCrt {
    /// The words of each prime, 16, 24, or 32: half of `n`'s. Zero where
    /// VG's CRT does not run.
    w: usize,
    /// `n` and `2^(128 * 2w) mod n`, at `2w` words each, then `2^(128w)`
    /// modulo `p` and modulo `q`, at `w` words each.
    pre: [u64; 6 * MAX_PRIME_WORDS],
    /// `n`, big-endian, in as many bytes as it takes.
    n: [u8; 16 * MAX_PRIME_WORDS],
    /// Each prime, big-endian, in `8w` bytes.
    p: [u8; 8 * MAX_PRIME_WORDS],
    q: [u8; 8 * MAX_PRIME_WORDS],
}

// SAFETY: every field is words, bytes, or a length, valid at zero.
unsafe impl low::Zeroable for IfmaCrt {}

impl Drop for IfmaCrt {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

/// Enters `vg_rsa_public_precomputed_checked_ifma` with the arguments its
/// contract, `pdChkContract`, names. VG declares its internal routines
/// without parameters, so Rust may only call one through an entry that
/// declares them; the jump leaves every register, and the return address, as
/// the caller set them.
#[unsafe(naked)]
unsafe extern "sysv64" fn public_vg(
    _out: *mut u8,
    _n_len: usize,
    _pre: *const u64,
    _pre_len: usize,
    _e: *const u8,
    _e_len: usize,
    _input: *const u8,
    _input_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_public_precomputed_checked_ifma::vg_rsa_public_precomputed_checked_ifma,
    );
}

/// As [`public_vg`], for `vg_rsa_private_crt_precomputed_ifma` and
/// `crtContractP`.
#[unsafe(naked)]
unsafe extern "sysv64" fn crt_vg(
    _out: *mut u8,
    _out_len: usize,
    _n: *const u8,
    _n_len: usize,
    _input: *const u8,
    _input_len: usize,
    _p: *const u8,
    _p_len: usize,
    _q: *const u8,
    _q_len: usize,
    _dp: *const u8,
    _dp_len: usize,
    _dq: *const u8,
    _dq_len: usize,
    _qinv: *const u8,
    _qinv_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
    _pre: *const u64,
    _pre_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_private_crt_precomputed_ifma::vg_rsa_private_crt_precomputed_ifma,
    );
}

/// As [`crt_vg`], for `vg_rsa_private_crt_precomputed_ifma512`.
#[unsafe(naked)]
unsafe extern "sysv64" fn crt_vg512(
    _out: *mut u8,
    _out_len: usize,
    _n: *const u8,
    _n_len: usize,
    _input: *const u8,
    _input_len: usize,
    _p: *const u8,
    _p_len: usize,
    _q: *const u8,
    _q_len: usize,
    _dp: *const u8,
    _dp_len: usize,
    _dq: *const u8,
    _dq_len: usize,
    _qinv: *const u8,
    _qinv_len: usize,
    _scratch: *mut u64,
    _scratch_len: usize,
    _pre: *const u64,
    _pre_len: usize,
) -> u32 {
    core::arch::naked_asm!(
        "jmp {f}",
        f = sym vg::vg_rsa_private_crt_precomputed_ifma512::vg_rsa_private_crt_precomputed_ifma512,
    );
}

/// The widest modulus, in 64-bit words.
const MAX_WORDS: usize = 128;

/// The widest prime VG's IFMA CRT takes, in 64-bit words.
const MAX_PRIME_WORDS: usize = 32;

/// The widest modulus, in bytes, whose CRT scratch goes on the stack.
const STACK_BYTES: usize = 256;

impl RsaIfma {
    /// For a key of a `k`-byte modulus and exponent `e`, where VG's routine
    /// takes its IFMA path: a 2048-, 3072-, or 4096-bit modulus and
    /// `e = 65537`.
    pub(crate) fn check(k: usize, e: u64) -> Option<Self> {
        if e != 65537 || !matches!(k, 256 | 384 | 512) {
            return None;
        }
        // Not `map(Self)`, whose translation Lean cannot check.
        let token = HaveAvx512ForRsa::check()?;
        Some(Self(token))
    }

    /// Writes `x^e mod n` to `out`, as long as `n`, for `pre` holding `n`
    /// and then `R^2 mod n`, `R = 2^(64w)`, in `w = ⌈out.len() / 8⌉`
    /// little-endian words each, and big-endian `e` and `x`.
    ///
    /// Returns whether it did: it refuses, writing zeros, an `n` that is
    /// even, outside 512 to 8192 bits, or longer than `out`, an `e` that is
    /// even, below 3, or of more than 33 bits, and an `x` not below `n`.
    /// Constant time in `x`.
    // Never inlined, holding its `Mcdt` throughout, as `low::mcdt` requires.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "k <= MAX_WORDS * 8 is asserted first, so w <= MAX_WORDS and 8 * w + 48 words fit in scratch"
    )]
    #[inline(never)]
    pub(crate) fn public(self, out: &mut [u8], pre: &[u64], e: &[u8], x: &[u8]) -> bool {
        // `vpmadd52luq` and `vpmadd52huq` multiply `x`, which may be secret.
        let _mcdt = low::Mcdt::enter();
        let k = out.len();
        let w = k.div_ceil(8);
        assert!((64..=MAX_WORDS * 8).contains(&k));
        assert!(pre.len() == 2 * w && x.len() == k && (1..=k).contains(&e.len()));
        let mut scratch = [Line([0; 8]); (8 * MAX_WORDS + 48) / 8];
        let scratch = &mut Line::words(&mut scratch)[..8 * w + 48];
        // SAFETY: `out` is `k` writable bytes, `pre` `2w` readable words,
        // `e` and `x` `e.len()` and `k` readable bytes, and `scratch`
        // `8w + 48` writable words, with `64 <= k <= 1024` and
        // `1 <= e.len() <= k`. They are distinct objects, so none overlaps
        // another, the return address, or the stack below it, or wraps the
        // address space. Its contract asks nothing of `pre`'s values, of
        // which only the result depends. The token proves the CPU features.
        let r = unsafe {
            asm_call!(unsafe extern "sysv64" public_vg(
                out.as_mut_ptr(),
                k,
                pre.as_ptr(),
                pre.len(),
                e.as_ptr(),
                e.len(),
                x.as_ptr(),
                k,
                scratch.as_mut_ptr(),
                scratch.len(),
            ))
        };
        r == 1
    }
}

impl IfmaCrt {
    /// The values VG's CRT takes for the key of `n`, `p`, and `q`, little-endian
    /// words, given `n`'s `R^2 mod n` for `R = 2^(64w)` and `n`'s `w` words:
    /// if the CPU runs it, for 2048-, 3072-, and 4096-bit moduli of primes as
    /// wide as each other, where it is the fastest. Otherwise, or if `n` is
    /// even or not `p q`, a value that
    /// [`IfmaCrt::runs`] refuses.
    pub(crate) fn new(n: &[u64], n_montifier: &[u64], p: &[u64], q: &[u64]) -> Self {
        Self::try_new(n, n_montifier, p, q).unwrap_or(Self {
            w: 0,
            pre: [0; 6 * MAX_PRIME_WORDS],
            n: [0; 16 * MAX_PRIME_WORDS],
            p: [0; 8 * MAX_PRIME_WORDS],
            q: [0; 8 * MAX_PRIME_WORDS],
        })
    }

    #[expect(
        clippy::arithmetic_side_effects,
        reason = "w is 16, 24, or 32 when 2 * w is taken"
    )]
    fn try_new(n: &[u64], n_montifier: &[u64], p: &[u64], q: &[u64]) -> Option<Self> {
        HaveAvx512ForRsa::check()?;
        let w = p.len();
        let sized = matches!(w, 16 | 24 | 32);
        if !sized || q.len() != w || n.len() != 2 * w || n_montifier.len() != 2 * w {
            return None;
        }
        Self::precompute(n, n_montifier, p, q)
    }

    /// [`IfmaCrt::try_new`] past its CPU and size checks, for `p` and `q` of
    /// `w` words and `n` and `n_montifier` of `2 w`. It runs on any CPU, so
    /// `admin/ctgrind` checks it, as Valgrind hides AVX-512 IFMA from
    /// `try_new`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "callers pass p and q of w = 16, 24, or 32 words and n and n_montifier of 2 * w, \
                  so 6 * w <= pre.len(), n's k <= 16 * w bytes, and every slice fits"
    )]
    fn precompute(n: &[u64], n_montifier: &[u64], p: &[u64], q: &[u64]) -> Option<Self> {
        let w = p.len();
        let Ok(n) = low::PosInt::<{ 2 * MAX_PRIME_WORDS }>::from_words(n) else {
            return None;
        };
        let Ok(p) = low::PosInt::<MAX_PRIME_WORDS>::from_words(p) else {
            return None;
        };
        let Ok(q) = low::PosInt::<MAX_PRIME_WORDS>::from_words(q) else {
            return None;
        };
        // The modulus `vg_rsa_private_precompute` takes: odd, and as many
        // words as `n_len` bytes make. It is public.
        if n.is_even() == 1 || n.as_words()[2 * w - 1] == 0 {
            return None;
        }
        // Its other requirement, revealing only the verdict, as the caller
        // has already checked it.
        let pq: low::PosInt<{ 2 * MAX_PRIME_WORDS }> = low::PosInt::mul(&p, &q);
        if low::ct::into_public(pq.equals(&n)) != 1 {
            return None;
        }

        let mut ifma = Self {
            w,
            pre: [0; 6 * MAX_PRIME_WORDS],
            n: [0; 16 * MAX_PRIME_WORDS],
            p: [0; 8 * MAX_PRIME_WORDS],
            q: [0; 8 * MAX_PRIME_WORDS],
        };
        let k = n.len_bytes();
        n.to_bytes_fixed(&mut ifma.n[..k]);
        p.to_bytes_fixed(&mut ifma.p[..8 * w]);
        q.to_bytes_fixed(&mut ifma.q[..8 * w]);
        let (pre_n, pre_p) = ifma.pre[..6 * w].split_at_mut(4 * w);
        pre_n[..2 * w].copy_from_slice(n.as_words());
        pre_n[2 * w..].copy_from_slice(n_montifier);
        pre_p[..w].copy_from_slice(p.montifier().as_words());
        pre_p[w..].copy_from_slice(q.montifier().as_words());
        Some(ifma)
    }

    /// Whether [`IfmaCrt::crt`] takes VG's form for two 512-bit multipliers,
    /// where it measured faster: with AVX-512 FP16, at every width, and on
    /// desktop Zen 5 at 2048 bits, as a Ryzen 9 9950X ran it. Zen 4 and mobile
    /// Zen 5 run it slower there, and 3072 and 4096 bits run both forms alike
    /// (kixel-ai/rind#1675, kixel-ai/rind#1727).
    fn takes_512(&self, token: HaveAvx512ForRsa) -> bool {
        token.fp16() || (self.w == 16 && token.is_desktop_zen5())
    }

    /// Whether VG's CRT runs for this key on this CPU.
    pub(crate) fn runs(&self) -> bool {
        self.w != 0
    }

    /// Writes `x^d mod n` to `out` by the CRT, for big-endian `x`, `dp`,
    /// `dq`, and `qinv`, `x` and `out` as long as `n` and the others as `p`'s
    /// words make.
    ///
    /// Returns whether it did: it refuses, writing zeros, an `x` not below
    /// `n` and a `qinv` not below `p`, revealing only that, and does nothing
    /// unless [`IfmaCrt::runs`]. Constant time in all but `n`.
    // Never inlined, holding its `Mcdt` throughout, as `low::mcdt` requires.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "new set w <= MAX_PRIME_WORDS, so 6 * w <= pre.len(), k <= 16 * MAX_PRIME_WORDS bytes, \
                  and 16 * k + 32 words fit in lines"
    )]
    #[inline(never)]
    pub(crate) fn crt(&self, out: &mut [u8], x: &[u8], dp: &[u8], dq: &[u8], qinv: &[u8]) -> bool {
        // `vpmadd52luq` and `vpmadd52huq` multiply the secrets.
        let _mcdt = low::Mcdt::enter();
        let w = self.w;
        // `new` checked the CPU wherever `w` is nonzero.
        let Some(token) = HaveAvx512ForRsa::check().filter(|_| w != 0) else {
            return false;
        };
        let (n, pre) = (&self.pre[..2 * w], &self.pre[..6 * w]);
        let k = low::bignum_bitsize(n).div_ceil(8);
        let p_len = 8 * w;
        assert!(out.len() == k && x.len() == k);
        assert!([dp.len(), dq.len(), qinv.len()] == [p_len; 3]);
        let (n_bytes, p, q) = (&self.n[..k], &self.p[..p_len], &self.q[..p_len]);
        let f = match self.takes_512(token) {
            true => crt_vg512,
            false => crt_vg,
        };
        if k > STACK_BYTES {
            crt_heap(out, x, dp, dq, qinv, pre, k, p_len, n_bytes, p, q, f)
        } else {
            crt_stack(out, x, dp, dq, qinv, pre, k, p_len, n_bytes, p, q, f)
        }
    }
}

/// [`IfmaCrt::crt`]'s call on stack scratch, for `k <= STACK_BYTES`. A frame of
/// its own, so that a wider key's call does not reserve its 33 KiB.
#[inline(never)]
fn crt_stack(
    out: &mut [u8],
    x: &[u8],
    dp: &[u8],
    dq: &[u8],
    qinv: &[u8],
    pre: &[u64],
    k: usize,
    p_len: usize,
    n_bytes: &[u8],
    p: &[u8],
    q: &[u8],
    f: CrtRoutine,
) -> bool {
    let mut stack = [Line([0; 8]); (16 * STACK_BYTES + 32) / 8];
    crt_lines(
        out, x, dp, dq, qinv, pre, k, p_len, n_bytes, p, q, f, &mut stack,
    )
}

/// [`IfmaCrt::crt`]'s call on heap scratch, up to 64 KiB, which it wipes, as it
/// holds values of the private key.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "k <= 16 * MAX_PRIME_WORDS bytes, and heap has the lines 16 * k + 32 words take"
)]
#[inline(never)]
fn crt_heap(
    out: &mut [u8],
    x: &[u8],
    dp: &[u8],
    dq: &[u8],
    qinv: &[u8],
    pre: &[u64],
    k: usize,
    p_len: usize,
    n_bytes: &[u8],
    p: &[u8],
    q: &[u8],
    f: CrtRoutine,
) -> bool {
    let mut heap = alloc::vec![Line([0; 8]); (16 * k + 32).div_ceil(8)];
    let scratch = &mut Line::words(&mut heap)[..16 * k + 32];
    let result = crt_call(
        out, x, dp, dq, qinv, pre, k, p_len, n_bytes, p, q, f, scratch,
    );
    low::zeroise(scratch);
    result
}

/// [`crt_call`] on the first `16 * k + 32` words of `lines`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "k <= STACK_BYTES, so 16 * k + 32 words fit in lines"
)]
#[inline(never)]
fn crt_lines(
    out: &mut [u8],
    x: &[u8],
    dp: &[u8],
    dq: &[u8],
    qinv: &[u8],
    pre: &[u64],
    k: usize,
    p_len: usize,
    n_bytes: &[u8],
    p: &[u8],
    q: &[u8],
    f: CrtRoutine,
    lines: &mut [Line],
) -> bool {
    let scratch = &mut Line::words(lines)[..16 * k + 32];
    crt_call(
        out, x, dp, dq, qinv, pre, k, p_len, n_bytes, p, q, f, scratch,
    )
}

type CrtRoutine = unsafe extern "sysv64" fn(
    *mut u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *const u8,
    usize,
    *mut u64,
    usize,
    *const u64,
    usize,
) -> u32;

/// The call to `f`, whose contract `crt` met for all but `scratch`.
#[inline(never)]
fn crt_call(
    out: &mut [u8],
    x: &[u8],
    dp: &[u8],
    dq: &[u8],
    qinv: &[u8],
    pre: &[u64],
    k: usize,
    p_len: usize,
    n_bytes: &[u8],
    p: &[u8],
    q: &[u8],
    f: CrtRoutine,
    scratch: &mut [u64],
) -> bool {
    // SAFETY: `out` is `k` writable bytes, `n_bytes` and `x` `k` readable
    // bytes, `p`, `dp`, `qinv`, `q`, and `dq` `p_len`, `scratch` `16k + 32`
    // writable words, and `pre` `2 * ⌈k / 8⌉ + 2 * max(2, ⌈p_len / 8⌉)`
    // readable words, with `64 <= k <= 1024` and `p_len < k`. They are
    // distinct objects, so none overlaps another, the return address, or
    // the stack below it, or wraps the address space. `new` computed
    // `pre` as `vg_rsa_private_precompute` does for these `n`, `p`, and
    // `q`, having checked `n` valid and `p q = n`. The token proves the
    // CPU features.
    let r = unsafe {
        asm_call!(unsafe extern "sysv64" (f)(
            out.as_mut_ptr(), k, n_bytes.as_ptr(), k, x.as_ptr(), k,
            p.as_ptr(), p_len, q.as_ptr(), p_len, dp.as_ptr(), p_len,
            dq.as_ptr(), p_len, qinv.as_ptr(), p_len,
            scratch.as_mut_ptr(), scratch.len(), pre.as_ptr(), pre.len(),
        ))
    };
    low::ct::into_public(r) == 1
}

/// A cache line of VG's scratch, which starts on one: VG measured its IFMA
/// CRT a sixth slower at 3072 and 4096 bits on scratch aligned to 8 bytes.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Line([u64; 8]);

impl Line {
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "lines is in memory, so its 8 * len words fit in usize"
    )]
    fn words(lines: &mut [Self]) -> &mut [u64] {
        // SAFETY: `Line` is `repr(C)` of 8 `u64`s with no padding, so `lines`
        // is `8 * lines.len()` contiguous initialized words, which this
        // borrows exclusively for as long as `lines`.
        unsafe { core::slice::from_raw_parts_mut(lines.as_mut_ptr().cast(), 8 * lines.len()) }
    }
}

#[cfg(test)]
mod tests {
    use super::super::adx_mux::tests::Rng;
    use super::super::ct_sde;
    use super::*;

    /// Under `admin/ctgrind`, VG's CRT values are computed from the primes
    /// without branching on them or indexing by them; only the public `n`
    /// may be, and whether `p q = n`.
    #[test]
    fn precompute_on_secret_primes() {
        for w in [16, 24, 32] {
            let mut rng = Rng(w as u64);
            let mut prime = || {
                let mut p: [u64; MAX_PRIME_WORDS] = rng.words(64 * w as u32);
                p[0] |= 1;
                p[w - 1] |= 1 << 63;
                p
            };
            let (mut p, mut q) = (prime(), prime());
            let pi = low::PosInt::<MAX_PRIME_WORDS>::from_words(&p[..w]).unwrap();
            let qi = low::PosInt::<MAX_PRIME_WORDS>::from_words(&q[..w]).unwrap();
            let n: low::PosInt<{ 2 * MAX_PRIME_WORDS }> = low::PosInt::mul(&pi, &qi);
            low::ct::secret_slice(&mut p);
            low::ct::secret_slice(&mut q);
            let montifier = n.pub_montifier();
            let ifma =
                IfmaCrt::precompute(n.as_words(), montifier.as_words(), &p[..w], &q[..w]).unwrap();
            assert_eq!(ifma.w, w);
            let pre = low::ct::into_public(ifma.pre);
            assert_eq!(&pre[..2 * w], n.as_words());
            assert_eq!(&pre[2 * w..4 * w], montifier.as_words());
            assert_eq!(
                &pre[4 * w..5 * w],
                low::ct::into_public(pi.montifier()).as_words()
            );
            assert_eq!(ifma.n[..16 * w], be(n.as_words(), 16 * w));
            let held = [ifma.p, ifma.q].map(low::ct::into_public);
            for (held, prime) in held.iter().zip([&pi, &qi]) {
                let prime = low::ct::into_public((*prime).clone());
                assert_eq!(held[..8 * w], be(prime.as_words(), 8 * w));
            }
        }
    }

    // Valgrind and BINSEC cannot run VG's IFMA routines. Their leakage is
    // VG's proven contracts, which `Rind.X86_64.VgRsaCt` imports; these check
    // the Rust around them, which force its CPU check, while
    // `admin/ct-binsec` stubs each routine by its contract (`CONTRACTS`), at
    // every width.

    /// The CRT of a key of secret `w`-word `p` and `q`, with the values
    /// `IfmaCrt` keeps for them, and secret `dp`, `dq`, `qinv`, and `x`. Only
    /// `n` and its Montgomery values are public.
    fn binsec_crt(form512: bool) {
        use low::ct::secret_slice;

        low::force_vg_contracts();
        super::super::cpu::force_rsa_form512(form512);
        let token = HaveAvx512ForRsa::check().expect("the IFMA check is forced");
        low::ct_binsec::checked(|| {
            for w in [16, 24, 32] {
                // The stubs need no key, as their contracts' leakage does not:
                // only an odd `n` whose top word is nonzero.
                let mut ifma = IfmaCrt {
                    w,
                    pre: [!0; 6 * MAX_PRIME_WORDS],
                    n: [!0; 16 * MAX_PRIME_WORDS],
                    p: [!0; 8 * MAX_PRIME_WORDS],
                    q: [!0; 8 * MAX_PRIME_WORDS],
                };
                secret_slice(&mut ifma.pre[4 * w..]);
                secret_slice(&mut ifma.p);
                secret_slice(&mut ifma.q);
                assert_eq!(ifma.takes_512(token), form512);
                let mut x = [1; 16 * MAX_PRIME_WORDS];
                let mut crt = [[1; 8 * MAX_PRIME_WORDS]; 3];
                secret_slice(&mut x);
                crt.iter_mut().for_each(|v| secret_slice(v));
                let [dp, dq, qinv] = crt.each_ref().map(|v| &v[..8 * w]);
                let mut out = [0; 16 * MAX_PRIME_WORDS];
                core::hint::black_box(ifma.crt(&mut out[..16 * w], &x[..16 * w], dp, dq, qinv));
                core::hint::black_box(&out);
            }
        });
    }

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_rsa_crt_ifma() {
        binsec_crt(false);
    }

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_rsa_crt_ifma512() {
        binsec_crt(true);
    }

    /// The public operation on a secret `x`.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_rsa_public_ifma() {
        low::force_vg_contracts();
        low::ct_binsec::checked(|| {
            for k in [256, 384, 512] {
                let ifma = RsaIfma::check(k, 65537).expect("the IFMA check is forced");
                let pre = [!0; 2 * 512 / 8];
                let x = low::ct::into_secret([1; 512]);
                let mut out = [0; 512];
                let (out, x) = (&mut out[..k], &x[..k]);
                core::hint::black_box(ifma.public(out, &pre[..k / 4], &[1, 0, 1], x));
                core::hint::black_box(out);
            }
        });
    }

    /// `words` as `bytes` big-endian bytes.
    fn be(words: &[u64], bytes: usize) -> Vec<u8> {
        let mut out = vec![0; bytes];
        let words = low::PosInt::<MAX_WORDS>::from_words(words).unwrap();
        words.to_bytes_fixed(&mut out);
        out
    }

    // `admin/ct-sde` runs the `_ifma_` and `_nofp16_` tests on Ice Lake,
    // which lacks AVX512_FP16, and the others on Sapphire Rapids, which has
    // it.

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma_2048() {
        trace_crt(16, false, false);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma_3072() {
        trace_crt(24, false, false);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma_4096() {
        trace_crt(32, false, false);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma512_2048() {
        trace_crt(16, true, true);
    }

    /// The form for two 512-bit multipliers without AVX-512 FP16, as desktop
    /// Zen 5 takes it at 2048 bits: Ice Lake is neither, so this forces the
    /// dispatch.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma512_nofp16_2048() {
        super::super::cpu::force_rsa_form512(true);
        trace_crt(16, false, true);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma512_3072() {
        trace_crt(24, true, true);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_crt_ifma512_4096() {
        trace_crt(32, true, true);
    }

    /// The CRT of a key of odd `w`-word `p` and `q` with their top bits set,
    /// and `dp`, `dq`, `qinv`, and `x` below `p`, `q`, `p`, and `n`, all
    /// from the seed. The exponentiations need no primes to take their
    /// path. The SDE model has AVX-512 FP16 if `fp16`, and the CRT takes the
    /// form for two 512-bit multipliers if `form512`.
    fn trace_crt(w: usize, fp16: bool, form512: bool) {
        let mut rng = Rng(ct_sde::seed());
        let bits = 64 * w as u32;
        let mut prime = || {
            let mut p: [u64; MAX_PRIME_WORDS] = rng.words(bits);
            p[0] |= 1;
            p[w - 1] |= 1 << 63;
            p
        };
        let (p, q) = (prime(), prime());
        let pi = low::PosInt::<MAX_PRIME_WORDS>::from_words(&p[..w]).unwrap();
        let qi = low::PosInt::<MAX_PRIME_WORDS>::from_words(&q[..w]).unwrap();
        let n: low::PosInt<{ 2 * MAX_PRIME_WORDS }> = low::PosInt::mul(&pi, &qi);
        let ifma = IfmaCrt::new(n.as_words(), n.pub_montifier().as_words(), &p[..w], &q[..w]);
        assert!(ifma.runs(), "AVX-512 IFMA");
        let token = HaveAvx512ForRsa::check().unwrap();
        assert_eq!(
            is_x86_feature_detected!("avx512fp16"),
            fp16,
            "the SDE model"
        );
        assert_eq!(
            ifma.takes_512(token),
            form512,
            "the test takes the other routine"
        );
        let mut below_top = |bits| {
            let mut v: [u64; 2 * MAX_PRIME_WORDS] = rng.words(bits);
            // Two top bits clear, so `x < 2^(2 bits - 2) <= n`, as VG's CRT
            // refuses a larger one, and each CRT value is below its prime.
            v[bits as usize / 64 - 1] >>= 2;
            v
        };
        let (dp, dq, qinv, x) = (
            below_top(bits),
            below_top(bits),
            below_top(bits),
            below_top(2 * bits),
        );
        let (dp, dq, qinv) = (be(&dp, 8 * w), be(&dq, 8 * w), be(&qinv, 8 * w));
        let x = be(&x, 16 * w);
        let mut out = vec![0; 16 * w];
        assert!(ct_sde::traced(|| ifma.crt(&mut out, &x, &dp, &dq, &qinv)));
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_public_ifma_2048() {
        trace_public(32);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_public_ifma_3072() {
        trace_public(48);
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_public_ifma_4096() {
        trace_public(64);
    }

    /// The public operation with `e = 65537` on an `x` from the seed, below a
    /// `k`-word `n` the same for every seed: it is constant time only in `x`.
    fn trace_public(k: usize) {
        let mut n: [u64; MAX_WORDS] = Rng(1).words(64 * k as u32);
        n[0] |= 1;
        n[k - 1] |= 1 << 63;
        let ni = low::PosInt::<MAX_WORDS>::from_words(&n[..k]).unwrap();
        let mut pre = n[..k].to_vec();
        pre.extend_from_slice(ni.pub_montifier().as_words());
        let mut x: [u64; MAX_WORDS] = Rng(ct_sde::seed()).words(64 * k as u32);
        x[k - 1] >>= 1;
        let x = be(&x, 8 * k);
        let mut out = vec![0; 8 * k];
        let ifma = RsaIfma::check(8 * k, 65537).expect("AVX-512 IFMA");
        let e = [1, 0, 1];
        assert!(ct_sde::traced(|| ifma.public(&mut out, &pre, &e, &x)));
    }
}
