// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::error::{Error, KeyFormatError};
use crate::low;

#[derive(Clone, Debug)]
pub(crate) struct RsaPublicKey {
    /// `n` and then `R^2 mod n`, `R = 2^(64w)`, in `w` little-endian words
    /// each for `n`'s `w`: the block pyca/verified-garbage's AVX-512 IFMA
    /// public operation reads, which it reads here in place.
    pre: [u64; 2 * MAX_PUBLIC_MODULUS_WORDS],
    /// `n`'s length in bits.
    bits: usize,
    pub(crate) e: u64,
    /// `-n^-1 mod 2^64`.
    n0: u64,
}

// Every field is words, a length, or an integer, all valid at zero.
impl low::Zeroable for RsaPublicKey {}

impl RsaPublicKey {
    /// The key of the big-endian modulus `n`, which may have leading zero
    /// bytes, and the exponent `e`.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "1 <= k <= MAX_PUBLIC_MODULUS_BYTES once checked, so 8 * k fits, n[0] and n[k - 1] exist, and n[0] is nonzero after the trim, so its leading zeros are below 8; w <= MAX_PUBLIC_MODULUS_WORDS, so 2 * w fits pre"
    )]
    pub(crate) fn new(n: &[u8], e: u64) -> Result<Self, Error> {
        low::Entry::assert_held();
        let n = low::trim_leading_zeroes(n);
        let k = n.len();
        if k == 0 || k > MAX_PUBLIC_MODULUS_BYTES {
            return Err(KeyFormatError::RsaModulus.into());
        }
        let bits = 8 * k - n[0].leading_zeros() as usize;
        if n[k - 1] & 1 == 0 || bits < MIN_PUBLIC_MODULUS_BITS {
            return Err(KeyFormatError::RsaModulus.into());
        }
        // As aws-lc requires: an even e has no inverse mod the even
        // (p - 1)(q - 1), e = 1 makes every message its own signature, and
        // 33 bits bounds the public operation's cost.
        if e.is_multiple_of(2) || e == 1 || e >> MAX_PUBLIC_EXPONENT_BITS != 0 {
            return Err(KeyFormatError::RsaExponent.into());
        }

        let w = bits.div_ceil(64);
        let mut pre = [0u64; 2 * MAX_PUBLIC_MODULUS_WORDS];
        Self::precompute(&mut pre[..2 * w], n, bits)?;
        let mut n0 = [0];
        low::bignum_negmodinv(&mut n0, &pre[..1]);
        Ok(Self {
            pre,
            bits,
            e,
            n0: n0[0],
        })
    }

    /// Writes `n` and then `R^2 mod n` to `pre`, `pre.len() / 2` words each,
    /// for the big-endian `n` of `bits` bits, with no leading zero byte, that
    /// `new` checked: by pyca/verified-garbage's routine where it is
    /// faster, and otherwise by `PosInt::pub_montifier`.
    #[expect(
        clippy::indexing_slicing,
        reason = "new passes pre of 2 * w words for n's w words, so both halves fit"
    )]
    fn precompute(pre: &mut [u64], n: &[u8], bits: usize) -> Result<(), Error> {
        if let Some(vg) = low::rsa_vg::Precompute::check(bits) {
            // The routine refuses only moduli `new` already has.
            if !vg.precompute(pre, n) {
                return Err(KeyFormatError::RsaModulus.into());
            }
            return Ok(());
        }
        let w = pre.len() / 2;
        let n = RsaPosInt::from_bytes(n)?;
        pre[..w].copy_from_slice(n.as_words());
        pre[w..].copy_from_slice(n.pub_montifier().as_words_with_len_of(&n));
        Ok(())
    }

    /// `n`'s words.
    fn words(&self) -> usize {
        self.bits.div_ceil(64)
    }

    /// `n`'s little-endian words.
    #[expect(
        clippy::indexing_slicing,
        reason = "n has at most MAX_PUBLIC_MODULUS_WORDS words, half of pre"
    )]
    pub(crate) fn n_words(&self) -> &[u64] {
        &self.pre[..self.words()]
    }

    /// `R^2 mod n`'s little-endian words, as many as `n`'s: what the CRT of
    /// a private key of this modulus takes.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "n has at most MAX_PUBLIC_MODULUS_WORDS words, half of pre"
    )]
    pub(crate) fn montifier_words(&self) -> &[u64] {
        let w = self.words();
        &self.pre[w..2 * w]
    }

    /// `n`, for arithmetic that takes a `PosInt`.
    #[expect(
        clippy::unwrap_used,
        reason = "n has at most MAX_PUBLIC_MODULUS_WORDS words, RsaPosInt's width"
    )]
    pub(crate) fn modulus(&self) -> RsaPosInt {
        RsaPosInt::from_words(self.n_words()).unwrap()
    }

    /// `R^2 mod n`, at `n`'s width.
    #[expect(
        clippy::unwrap_used,
        reason = "n has at most MAX_PUBLIC_MODULUS_WORDS words, RsaPosInt's width"
    )]
    fn montifier(&self) -> RsaPosInt {
        RsaPosInt::from_words(self.montifier_words()).unwrap()
    }

    pub(crate) fn modulus_len_bytes(&self) -> usize {
        self.bits.div_ceil(8)
    }

    pub(crate) fn modulus_len_bits(&self) -> usize {
        self.bits
    }

    /// m = c ** e mod n
    ///
    /// Constant time in `c`, which is secret when encrypting or checking a
    /// private operation, apart from whether it is below `n`.
    pub(crate) fn public_op(&self, mut c: RsaPosInt) -> Result<RsaPosInt, Error> {
        let n = self.modulus();
        if !low::ct::into_public(c.less_than(&n)) {
            return Err(Error::WrongLength);
        }
        c.expand(&n);

        #[cfg(rind_backend = "x86_64")]
        if let Some(ifma) = low::RsaIfma::check(self.modulus_len_bytes(), self.e) {
            return self.public_op_ifma(ifma, &c);
        }

        // bring c into montgomery domain, c_mont = c * M^2 * M^-1 mod n
        let c_mont = c.to_montgomery(&self.montifier(), &n);

        // e's top bit is set, so the accumulator starts at c. Each product
        // goes to the other of these, which becomes the accumulator. A flag
        // names it rather than swapped references, which Aeneas cannot
        // translate, so `proofs/` can prove RSA verification.
        let (mut a, mut b) = (c_mont.clone(), RsaPosInt::zero());
        let mut in_a = true;

        for bit in (0..self.e.ilog2()).rev() {
            if in_a {
                a.mont_sqr_into(&mut b, &n, self.n0);
            } else {
                b.mont_sqr_into(&mut a, &n, self.n0);
            }
            in_a = !in_a;

            // e is odd, so the last step multiplies, and by c itself rather
            // than c_mont it takes the result out of the montgomery domain
            // too, saving a multiplication.
            let mask = 1 << bit;
            if self.e & mask == mask {
                let term = if bit == 0 { &c } else { &c_mont };
                if in_a {
                    a.mont_mul_into(term, &mut b, &n, self.n0);
                } else {
                    b.mont_mul_into(term, &mut a, &n, self.n0);
                }
                in_a = !in_a;
            }
        }

        Ok(if in_a { a } else { b })
    }

    /// Writes `x^e mod n` to `out`, for big-endian `x` and `out` as long as
    /// `n`, refusing an `x` not below `n` or of another length.
    ///
    /// For public `x` alone, such as a signature: off the IFMA path,
    /// `from_bytes` reads how many leading zero bytes it has.
    pub(crate) fn public_op_bytes(&self, x: &[u8], out: &mut [u8]) -> Result<(), Error> {
        let k = self.modulus_len_bytes();
        if x.len() != k || out.len() != k {
            return Err(Error::WrongLength);
        }

        #[cfg(rind_backend = "x86_64")]
        if let Some(ifma) = low::RsaIfma::check(k, self.e) {
            return self.public_ifma(ifma, out, x);
        }

        let c = RsaPosInt::from_bytes(x)?;
        let m = self.public_op(c)?;
        m.to_bytes_fixed(out);
        Ok(())
    }

    /// [`Self::public_op`] by pyca/verified-garbage's routine, for `c`
    /// below `n` and at its width.
    #[cfg(rind_backend = "x86_64")]
    #[expect(
        clippy::indexing_slicing,
        reason = "n has at most MAX_PUBLIC_MODULUS_BYTES bytes, so k fits the buffers"
    )]
    fn public_op_ifma(&self, ifma: low::RsaIfma, c: &RsaPosInt) -> Result<RsaPosInt, Error> {
        let k = self.modulus_len_bytes();
        let mut x = [0u8; MAX_PUBLIC_MODULUS_BYTES];
        c.to_bytes_fixed(&mut x[..k]);
        let mut m = [0u8; MAX_PUBLIC_MODULUS_BYTES];
        self.public_ifma(ifma, &mut m[..k], &x[..k])?;
        // As wide as `n`, without reading `m`'s value.
        RsaPosInt::from_secret_bytes(&m[..k])
    }

    /// Writes `x^e mod n` to `out` by pyca/verified-garbage's routine, which
    /// reads the key's block in place, for `x` and `out` as long as `n`.
    #[cfg(rind_backend = "x86_64")]
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "n has at most MAX_PUBLIC_MODULUS_WORDS words, half of pre"
    )]
    fn public_ifma(&self, ifma: low::RsaIfma, out: &mut [u8], x: &[u8]) -> Result<(), Error> {
        // `RsaIfma::check` passed, so `e` is 65537.
        const E: [u8; 3] = [1, 0, 1];
        // `new` checked `n` as the routine does, and the caller `x`'s
        // length; the routine refuses an `x` not below `n`.
        if !ifma.public(out, &self.pre[..2 * self.words()], &E, x) {
            return Err(Error::WrongLength);
        }
        Ok(())
    }

    /// `c^e mod n` by pyca/verified-garbage's routine, and by square and
    /// multiply on [`Self::mul`], for `c` below `n`, where the former runs.
    #[cfg(test)]
    #[cfg(rind_backend = "x86_64")]
    pub(crate) fn public_op_both(&self, c: &RsaPosInt) -> Option<[RsaPosInt; 2]> {
        let ifma = low::RsaIfma::check(self.modulus_len_bytes(), self.e)?;
        let mut c = c.clone();
        c.expand(&self.modulus());
        let mut want = c.clone();
        for bit in (0..self.e.ilog2()).rev() {
            want = self.mul(&want, &want);
            if self.e >> bit & 1 == 1 {
                want = self.mul(&want, &c);
            }
        }
        Some([self.public_op_ifma(ifma, &c).unwrap(), want])
    }

    /// a * b mod n, for `a` and `b` below `n`. Constant time in both.
    pub(crate) fn mul(&self, a: &RsaPosInt, b: &RsaPosInt) -> RsaPosInt {
        let n = self.modulus();
        // a * b * R^-1, then * R^2 * R^-1.
        a.mont_mul(b, &n, self.n0)
            .mont_mul(&self.montifier(), &n, self.n0)
    }
}

const MAX_PUBLIC_MODULUS_BITS: usize = 8192;
const MAX_PUBLIC_MODULUS_WORDS: usize = MAX_PUBLIC_MODULUS_BITS / 64;
pub(crate) const MAX_PUBLIC_MODULUS_BYTES: usize = MAX_PUBLIC_MODULUS_BITS / 8;

const MAX_PUBLIC_EXPONENT_BITS: u32 = 33;

// Legacy verification's floor counted in whole bytes, as ring counts it:
// the fewest bits that fill 1024 bits' 128 bytes. Each algorithm then holds
// its own floor in `VerificationAlgorithm`; anything smaller is refused
// outright.
const MIN_PUBLIC_MODULUS_BITS: usize = 1017;

type RsaPosInt = low::PosInt<MAX_PUBLIC_MODULUS_WORDS>;

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn smoke() {
        let n: &[u8] = b"\xe4\x46\x29\x68\xe3\xe2\x9c\xe7\x3b\xe8\xac\xda\xf9\xd5\x92\xbe\x99\x04\x36\x3a\xef\x33\x99\xf7\x93\xb9\x17\x13\x42\x9c\xea\xf9\x63\xa1\xe5\xc6\xbb\x57\x71\x4c\xc1\x46\x01\xec\xac\x5a\xe5\xb8\x95\x43\xaa\xfa\x68\x3d\x50\x73\x87\xfc\x83\x04\x66\x1f\xab\x1e\x0c\x6e\xf0\x32\x50\x63\x21\xc6\x74\xec\xe4\xf6\x7a\xb2\x94\xbe\xae\x81\x66\x3e\x1a\xa6\x98\xcd\x5b\x78\x2c\x7b\xf4\xdf\x39\x76\xf1\x5e\x88\xda\xa2\xe0\xe8\x2e\xb5\x83\xdb\x1b\x56\xe4\x6b\x6f\x4e\x3c\xde\x9f\x00\x7e\x3b\x8f\x8f\x5c\xb8\x55\x04\x22\xea\x1f\x6d\x92\xe1\x08\x76\x2a\x68\xc5\x35\xd2\x37\x9a\x54\xdc\xf7\x4f\x19\x38\xdb\x77\x02\xd9\xf9\x72\x4d\x7f\x98\xa5\xe3\x7c\xef\x06\xc7\xb0\x3f\x58\xbc\x9d\x38\x72\x8a\xac\x18\x03\xb9\xee\x60\xe7\x6e\x18\xf6\x90\x87\xb3\x8a\x5f\xbb\x95\xd0\x99\x09\x5b\x2c\xda\x4b\xd7\x88\xaa\x2a\x05\x07\x38\xae\xf6\xa1\x6e\x93\x00\x1f\xc3\x6b\xb4\xdc\x6b\xc1\xc6\x06\x1e\x34\x9c\x5b\x2b\xd6\x50\x5d\x64\xd9\x05\xdb\x95\xa0\xe1\x2c\xb3\xb1\x5b\xa4\x90\xa2\xa7\xcc\xbf\x10\xaf\x12\xe3\x16\xb3\xde\xc5\x4f\xb1\xb6\x63\x68\xd8\xd9\xb1";
        let c = RsaPosInt::from_bytes(b"\x00\x0b\x36\xb5\xc6\xd9\x32\xd0\x18\xa6\x31\x99\x82\xf6\xba\x83\xd5\x1b\xb6\xdb\x84\x99\x87\xc0\xe9\x8f\x06\x63\xac\x8d\xe4\x43\xb0\x45\xd3\x01\x3e\x03\xba\xed\xd0\xa9\xc6\x49\x08\x63\x22\x29\x0f\x1f\xf3\x25\xef\xfe\x65\xff\x27\xf2\x5d\xc6\xe7\x79\xe9\x5f\xd2\xf5\x09\x0c\x28\xfe\xe5\x6c\x75\x24\x0a\x79\xe4\xf6\x9e\x2b\x5b\x52\x71\xb6\x22\xd8\x08\x97\xea\xbd\x4b\x06\x53\xa6\x2e\xb9\x26\x91\x0f\xc7\x34\xa4\x5d\x3b\x9d\x23\xc0\x10\xf8\x82\xa7\xbb\x8c\x50\x35\x7d\x44\x9d\x14\x00\xcf\x5a\xe0\x92\xeb\x83\x60\x9a\x48\xbc\xac\xe0\x20\xd7\x44\xc9\xe7\xf7\x66\x25\x04\x0e\xa9\x20\x9c\xb6\x23\x02\x8f\x2b\xa3\x86\xfa\x23\x4e\xdd\xe9\xf8\xc8\xa4\x63\x65\x4c\x9d\x52\x24\x4a\x0d\x0a\xd6\x2d\x94\x95\x64\x45\xaa\xf9\xf5\x26\x8b\xf7\x21\xf7\x6a\xf9\x19\x46\xbc\x2e\xeb\x2a\xaf\x0f\x31\x2f\x27\x86\x4e\xd4\x2e\xf7\xbc\x0f\x14\xce\x75\xef\x93\xad\x3a\x84\x3a\xb3\x29\x6f\xe9\xd7\x33\xd8\x6c\xbe\x20\x11\xf3\x92\x3c\x16\x78\x0b\xc4\x79\xaa\x8d\xeb\xb1\xd1\xe2\xda\xf3\xd7\x43\x92\x72\x8c\x81\x52\x3d\xf1\xc9\x7e\x7c\xfd\x0e\xb2\x02\x84\x51").unwrap();

        let k = RsaPublicKey::new(n, 0x10001).unwrap();
        let m = k.public_op(c).unwrap();
        println!("m = {m:016x?}");

        let mut mb = [0; 256];
        let mb = m.to_bytes(&mut mb).unwrap();
        println!("m = {mb:02x?}");
    }
}
