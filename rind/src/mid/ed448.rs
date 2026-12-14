// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! RFC 8032's pure Ed448, with the empty context, over edwards448:
//! x^2 + y^2 = 1 + d x^2 y^2 on `low::p448`, with d = -39081. Points are
//! projective, under section 5.2.4's formulas, which are complete since d
//! is not a square. Scalars modulo the base point's order L are 32-bit
//! limbs, reduced a limb at a time with 2^446 = C mod L. Written for rind
//! from the RFC, and tested against `test::reference`'s textbook arithmetic.

use crate::error::{Error, KeyFormatError};
use crate::low::{self, Entry, ct, p448::Field, public_naf};
use crate::mid::rng::{RandomSource, SystemRandom};
use crate::mid::sha3::Shake256Sponge;

/// Section 5.2's `dom4(0, "")`, which each pure Ed448 hash but the key's
/// starts with.
const DOM4: &[u8] = b"SigEd448\0\0";

/// L = 2^446 - C, the base point's prime order.
const L: [u32; 14] = [
    0xab5844f3, 0x2378c292, 0x8dc58f55, 0x216cc272, 0xaed63690, 0xc44edb49, 0x7cca23e9, 0xffffffff,
    0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff, 0x3fffffff,
];

/// 2^446 mod L, which is below 2^224.
const C: [u32; 7] = [
    0x54a7bb0d, 0xdc873d6d, 0x723a70aa, 0xde933d8d, 0x5129c96f, 0x3bb124b6, 0x8335dc16,
];

/// -d.
const MINUS_D: u16 = 39081;

/// The base point's coordinates, from section 5.2.
const BASE_X: [u8; 56] = [
    0x5e, 0xc0, 0x0c, 0xc7, 0x2b, 0xa8, 0x26, 0x26, 0x8e, 0x93, 0x00, 0x8b, 0xe1, 0x80, 0x3b, 0x43,
    0x11, 0x65, 0xb6, 0x2a, 0xf7, 0x1a, 0xae, 0x12, 0x64, 0xa4, 0xd3, 0xa3, 0x24, 0xe3, 0x6d, 0xea,
    0x67, 0x17, 0x0f, 0x47, 0x70, 0x65, 0x14, 0x9e, 0xda, 0x36, 0xbf, 0x22, 0xa6, 0x15, 0x1d, 0x22,
    0xed, 0x0d, 0xed, 0x6b, 0xc6, 0x70, 0x19, 0x4f,
];
const BASE_Y: [u8; 56] = [
    0x14, 0xfa, 0x30, 0xf2, 0x5b, 0x79, 0x08, 0x98, 0xad, 0xc8, 0xd7, 0x4e, 0x2c, 0x13, 0xbd, 0xfd,
    0xc4, 0x39, 0x7c, 0xe6, 0x1c, 0xff, 0xd3, 0x3a, 0xd7, 0xc2, 0xa0, 0x05, 0x1e, 0x9c, 0x78, 0x87,
    0x40, 0x98, 0xa3, 0x6c, 0x73, 0x73, 0xea, 0x4b, 0x62, 0xc7, 0xc9, 0x56, 0x37, 0x20, 0x76, 0x88,
    0x24, 0xbc, 0xb6, 0x6e, 0x71, 0x46, 0x3f, 0x69,
];

// Limbs, for which all zeroes is a value.
impl low::Zeroable for Point {}
impl low::Zeroable for Scalar {}

/// A private key: its 57-byte seed and what section 5.2.5 expands it to.
pub(crate) struct SigningKey {
    seed: [u8; 57],
    s: Scalar,
    prefix: [u8; 57],
    verifying_key: VerifyingKey,
}

impl SigningKey {
    pub(crate) fn generate() -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let mut seed = [0; 57];
        SystemRandom.fill(&mut seed)?;
        Ok(Self::from_seed(&seed))
    }

    /// Section 5.2.5's key generation from the seed.
    pub(crate) fn from_seed(seed: &[u8; 57]) -> Self {
        let _entry = Entry::new_secret();
        // Mark rind's own copy secret, never the caller's buffer.
        let seed = ct::into_secret(*seed);
        let (mut lower, prefix) = halves(&shake(&[&seed]));
        // Clear the two low bits and the last byte, and set bit 447.
        lower[0] &= 0xfc;
        lower[55] |= 0x80;
        lower[56] = 0;
        // Reducing modulo L leaves [s]B as it is.
        let s = Scalar::reduce(&limbs::<15>(&lower));
        let verifying_key = ct::into_public(VerifyingKey::new(Point::base().mul(&s)));
        Self {
            seed,
            s,
            prefix,
            verifying_key,
        }
    }

    /// Section 5.2.6's signing, deterministic.
    pub(crate) fn sign(&self, message: &[u8]) -> [u8; 114] {
        let _entry = Entry::new_secret();
        let r = Scalar::from_hash(&shake(&[DOM4, &self.prefix, message]));
        let big_r = Point::base().mul(&r).encode();
        let k = Scalar::from_hash(&shake(&[DOM4, &big_r, &self.verifying_key.bytes, message]));
        let s = Scalar::mul_add(&k, &self.s, &r).to_bytes();
        let mut signature = [0; 114];
        signature[..57].copy_from_slice(&big_r);
        signature[57..].copy_from_slice(&s);
        ct::into_public(signature)
    }

    pub(crate) fn verifying_key(&self) -> &VerifyingKey {
        &self.verifying_key
    }

    pub(crate) fn seed(&self) -> &[u8; 57] {
        &self.seed
    }
}

// Bytes and limbs.
impl low::Zeroable for SigningKey {}
impl low::Zeroable for VerifyingKey {}

impl Drop for SigningKey {
    fn drop(&mut self) {
        // Whole, so the padding the 57-byte fields leave goes too, and the
        // public key, so `tests/zeroing.rs` can check every byte.
        low::zeroise_value(self);
    }
}

/// A public key: its encoding, and the point it decodes to, with Z = 1.
#[derive(Clone)]
pub(crate) struct VerifyingKey {
    bytes: [u8; 57],
    point: Point,
}

impl VerifyingKey {
    fn new(point: Point) -> Self {
        let (x, y) = point.affine();
        Self {
            bytes: encode(x, y),
            point: Point {
                x,
                y,
                z: Field::small(1),
            },
        }
    }

    /// Section 5.2.3's decoding, refusing an encoding off the curve or not
    /// canonical, and a point of small order, with which forged signatures
    /// verify.
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_public();
        let bytes: [u8; 57] = bytes.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        let point = Point::decode(&bytes).ok_or(KeyFormatError::NotOnCurve)?;
        // The points of order 1, 2, and 4 are those with x or y zero.
        if point.x.mul(point.y).is_zero() == 1 {
            return Err(KeyFormatError::SmallOrder.into());
        }
        Ok(Self { bytes, point })
    }

    /// Section 5.2.7's verification, comparing [S]B - [k]A with R as
    /// encodings: the one RFC 8032 calls sufficient. The computed encoding
    /// is canonical, so this also refuses an R that is not, and S must be
    /// below L.
    pub(crate) fn verify(&self, signature: &[u8], message: &[u8]) -> Result<(), Error> {
        let _entry = Entry::new_public();
        if signature.len() != 114 {
            return Err(Error::BadSignature);
        }
        let (r, s) = signature.split_at(57);
        let s = Scalar::canonical(s).ok_or(Error::BadSignature)?;
        let k = Scalar::from_hash(&shake(&[DOM4, r, &self.bytes, message]));
        let check = Point::mul_add_vartime(&s, &Point::base(), &k, &self.point.neg());
        match check.encode()[..] == *r {
            true => Ok(()),
            false => Err(Error::BadSignature),
        }
    }

    pub(crate) fn bytes(&self) -> &[u8; 57] {
        &self.bytes
    }
}

/// SHAKE256 of the concatenated `parts`, 114 bytes of it.
fn shake(parts: &[&[u8]]) -> [u8; 114] {
    let mut sponge = Shake256Sponge::new();
    for part in parts {
        sponge.absorb(part);
    }
    let mut out = [0; 114];
    sponge.finish().squeeze(&mut out);
    out
}

fn halves(h: &[u8; 114]) -> ([u8; 57], [u8; 57]) {
    let (mut lower, mut upper) = ([0; 57], [0; 57]);
    lower.copy_from_slice(&h[..57]);
    upper.copy_from_slice(&h[57..]);
    (lower, upper)
}

/// `bytes` as little-endian 32-bit limbs, zero above them.
fn limbs<const N: usize>(bytes: &[u8]) -> [u32; N] {
    let mut limbs = [0; N];
    for (limb, chunk) in limbs.iter_mut().zip(bytes.chunks(4)) {
        *limb = chunk
            .iter()
            .rev()
            .fold(0, |acc, &byte| (acc << 8) | u32::from(byte));
    }
    limbs
}

/// Section 5.2.2's encoding of an affine point: y, then a byte holding the
/// low bit of x in its top bit.
fn encode(x: Field, y: Field) -> [u8; 57] {
    let mut out = [0; 57];
    out[..56].copy_from_slice(&y.encode());
    out[56] = (x.encode()[0] & 1) << 7;
    out
}

/// A projective point (X : Y : Z), the affine (X/Z, Y/Z).
#[derive(Clone, Copy)]
struct Point {
    x: Field,
    y: Field,
    z: Field,
}

impl Point {
    const IDENTITY: Self = Self {
        x: Field::ZERO,
        y: Field::small(1),
        z: Field::small(1),
    };

    fn base() -> Self {
        Self {
            x: Field::decode(&BASE_X),
            y: Field::decode(&BASE_Y),
            z: Field::small(1),
        }
    }

    /// Section 5.2.3: y below p, then x = sqrt((y^2 - 1) / (d y^2 - 1))
    /// with the low bit that the top bit of the last byte gives.
    fn decode(bytes: &[u8; 57]) -> Option<Self> {
        let (y, last) = bytes.split_first_chunk::<56>()?;
        let &[last] = last else { return None };
        // The last byte's other bits are y's, so any set puts y above p.
        if last & 0x7f != 0 {
            return None;
        }
        let y = Field::canonical(y)?;
        let one = Field::small(1);
        let y2 = y.mul(y);
        let u = y2.sub(one).carry();
        let v = Field::small(MINUS_D).mul(y2).add(one).carry().neg();
        let (x, is_root) = Field::sqrt_ratio(u, v);
        let sign = last >> 7;
        if is_root == 0 || (x.is_zero() == 1 && sign == 1) {
            return None;
        }
        let x = Field::select(x, x.neg(), (x.encode()[0] & 1) ^ sign);
        Some(Self { x, y, z: one })
    }

    fn affine(&self) -> (Field, Field) {
        let z = self.z.invert();
        (self.x.mul(z), self.y.mul(z))
    }

    fn encode(&self) -> [u8; 57] {
        let (x, y) = self.affine();
        encode(x, y)
    }

    fn neg(&self) -> Self {
        Self {
            x: self.x.neg(),
            ..*self
        }
    }

    /// `b` if `bit` is one, else `a`.
    fn select(a: Self, b: Self, bit: u8) -> Self {
        Self {
            x: Field::select(a.x, b.x, bit),
            y: Field::select(a.y, b.y, bit),
            z: Field::select(a.z, b.z, bit),
        }
    }

    /// Section 5.2.4's addition, with E = d C D negated: F = B - E and
    /// G = B + E.
    fn add(&self, q: &Self) -> Self {
        let a = self.z.mul(q.z);
        let b = a.loose().square();
        let c = self.x.mul(q.x);
        let d = self.y.mul(q.y);
        let minus_e = Field::small(MINUS_D).mul(c.mul(d));
        let f = b.add(minus_e);
        let g = b.sub(minus_e);
        let h = self.x.add(self.y).mul(q.x.add(q.y));
        Self {
            x: a.loose().mul(f).loose().mul(h.sub(c.add(d).carry())),
            y: a.loose().mul(g).loose().mul(d.sub(c)),
            z: f.mul(g),
        }
    }

    /// Section 5.2.4's doubling.
    fn double(&self) -> Self {
        let b = self.x.add(self.y).square();
        let c = self.x.loose().square();
        let d = self.y.loose().square();
        let e = c.add(d).carry();
        let h = self.z.loose().square();
        let j = e.sub(h.add(h).carry());
        Self {
            x: b.sub(e).mul(j),
            y: e.loose().mul(c.sub(d)),
            z: e.loose().mul(j),
        }
    }

    /// [s]P in constant time: each signed radix-16 digit of `s` picks one
    /// of P to 8P, or the identity, by a scan of all eight.
    fn mul(&self, s: &Scalar) -> Self {
        let mut table = [*self; 8];
        let mut multiple = *self;
        for entry in table.iter_mut().skip(1) {
            multiple = multiple.add(self);
            *entry = multiple;
        }
        let mut acc = Self::IDENTITY;
        for &digit in s.signed_radix16().iter().rev() {
            acc = acc.double().double().double().double();
            acc = acc.add(&Self::lookup(&table, digit));
        }
        acc
    }

    /// `digit` times P, from the multiples P to 8P in `table`, without a
    /// branch or index that depends on `digit`.
    fn lookup(table: &[Self; 8], digit: i8) -> Self {
        // All ones if negative.
        let sign = digit >> 7;
        let magnitude = (digit ^ sign).wrapping_sub(sign) as u8;
        let mut point = Self::IDENTITY;
        for (multiple, entry) in (1u8..).zip(table) {
            let hit = (u32::from(multiple ^ magnitude).wrapping_sub(1) >> 31) as u8;
            point = Self::select(point, *entry, hit);
        }
        Self {
            x: Field::select(point.x, point.x.neg(), (sign & 1) as u8),
            ..point
        }
    }

    /// [a]P + [b]Q, for public scalars: interleaved width-5 non-adjacent
    /// forms, so it runs in time that depends on them.
    fn mul_add_vartime(a: &Scalar, p: &Self, b: &Scalar, q: &Self) -> Self {
        let (a, b) = (a.naf(), b.naf());
        let (p, q) = (p.odd_multiples(), q.odd_multiples());
        let mut acc = Self::IDENTITY;
        let digits = a.iter().zip(&b).rev();
        for (&da, &db) in digits.skip_while(|&(&da, &db)| da == 0 && db == 0) {
            acc = acc.double();
            acc = acc.add_digit(&p, da);
            acc = acc.add_digit(&q, db);
        }
        acc
    }

    /// P, 3P, 5P, up to 15P.
    fn odd_multiples(&self) -> [Self; 8] {
        let double = self.double();
        let mut table = [*self; 8];
        let mut multiple = *self;
        for entry in table.iter_mut().skip(1) {
            multiple = multiple.add(&double);
            *entry = multiple;
        }
        table
    }

    /// Adds `digit` times the point whose odd multiples `table` holds, for
    /// a public digit, zero or odd below 16 in magnitude.
    fn add_digit(&self, table: &[Self; 8], digit: i8) -> Self {
        match table.get(usize::from(digit.unsigned_abs() / 2)) {
            Some(multiple) if digit > 0 => self.add(multiple),
            Some(multiple) if digit < 0 => self.add(&multiple.neg()),
            _ => *self,
        }
    }
}

/// An integer below L, as little-endian 32-bit limbs.
#[derive(Clone, Copy)]
struct Scalar([u32; 14]);

impl Scalar {
    fn from_hash(hash: &[u8; 114]) -> Self {
        Self::reduce(&limbs::<29>(hash))
    }

    /// A signature's S, if it is 57 bytes encoding an integer below L.
    fn canonical(bytes: &[u8]) -> Option<Self> {
        let (low, high) = bytes.split_first_chunk::<56>()?;
        if *high != [0] {
            return None;
        }
        let limbs = limbs::<14>(low);
        limbs.iter().rev().lt(L.iter().rev()).then_some(Self(limbs))
    }

    fn to_bytes(self) -> [u8; 57] {
        let mut bytes = [0; 57];
        for (chunk, limb) in bytes.as_chunks_mut::<4>().0.iter_mut().zip(self.0) {
            *chunk = limb.to_le_bytes();
        }
        bytes
    }

    /// `x` modulo L, in constant time, by Horner's rule a limb at a time,
    /// most significant first. Each step's acc * 2^32 + limb is below
    /// 2^478, so its bits from 446 up, `hi`, fit a limb, and folding them
    /// down as hi * C leaves a value below 2^446 + 2^256, which is below
    /// 2L, so one conditional subtraction reduces it. Its arithmetic wraps,
    /// though hi * c + limb + carry never exceeds 2^64 - 1, so a debug
    /// build's overflow checks do not branch on the secret.
    fn reduce(x: &[u32]) -> Self {
        let mut acc = [0u32; 14];
        for &limb in x.iter().rev() {
            let hi = (acc[13] << 2) | (acc[12] >> 30);
            let mut lo = [0u32; 14];
            lo[0] = limb;
            lo[1..].copy_from_slice(&acc[..13]);
            lo[13] &= (1 << 30) - 1;
            let mut carry = 0u64;
            for (i, word) in lo.iter_mut().enumerate() {
                let fold = C
                    .get(i)
                    .map_or(0, |&c| u64::from(hi).wrapping_mul(u64::from(c)));
                let sum = fold.wrapping_add(u64::from(*word)).wrapping_add(carry);
                *word = sum as u32;
                carry = sum >> 32;
            }
            acc = subtract_l_if_above(lo);
        }
        Self(acc)
    }

    /// k s + r modulo L: a schoolbook product, below L^2 + L, then
    /// [`Self::reduce`]. A limb product plus two limbs is at most 2^64 - 1,
    /// and wraps, so a debug build's overflow checks do not branch on the
    /// secret.
    #[expect(
        clippy::indexing_slicing,
        reason = "i and j are below 14, so i + j and i + 14 are below 28"
    )]
    #[cfg_attr(
        not(test),
        expect(
            clippy::arithmetic_side_effects,
            reason = "i and j are below 14, so i + j and i + 14 are below 28"
        )
    )]
    fn mul_add(k: &Self, s: &Self, r: &Self) -> Self {
        let mut wide = [0u32; 28];
        wide[..14].copy_from_slice(&r.0);
        for (i, &ki) in k.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &sj) in s.0.iter().enumerate() {
                let t = u64::from(ki)
                    .wrapping_mul(u64::from(sj))
                    .wrapping_add(u64::from(wide[i + j]))
                    .wrapping_add(carry);
                wide[i + j] = t as u32;
                carry = t >> 32;
            }
            wide[i + 14] = carry as u32;
        }
        Self::reduce(&wide)
    }

    /// Digits in [-8, 8), and a last of zero or one, whose sum at powers of
    /// 16 is the scalar, computed in constant time. nibble + carry is at
    /// most 16, and wraps, so a debug build's overflow checks do not branch
    /// on the secret.
    #[cfg_attr(
        not(test),
        expect(
            clippy::arithmetic_side_effects,
            reason = "i is below 8, so 4 i is below 32"
        )
    )]
    fn signed_radix16(&self) -> [i8; 113] {
        let mut digits = [0i8; 113];
        let mut carry = 0u8;
        let nibbles = (self.0.iter()).flat_map(|limb| (0..8).map(move |i| (limb >> (4 * i)) & 15));
        for (digit, nibble) in digits.iter_mut().zip(nibbles) {
            let v = (nibble as u8).wrapping_add(carry);
            carry = v.wrapping_add(8) >> 4;
            *digit = (v as i8).wrapping_sub((carry << 4) as i8);
        }
        digits[112] = carry as i8;
        digits
    }

    fn naf(&self) -> [i8; 449] {
        let mut words = [0u64; 7];
        for (word, &[low, high]) in words.iter_mut().zip(self.0.as_chunks::<2>().0) {
            *word = (u64::from(high) << 32) | u64::from(low);
        }
        let mut digits = [0; 449];
        public_naf::<5>(&words, &mut digits);
        digits
    }
}

/// x - L if x is at least L, else x, for x below 2L, in constant time.
fn subtract_l_if_above(x: [u32; 14]) -> [u32; 14] {
    let mut diff = [0u32; 14];
    let mut borrow = 0u64;
    for ((d, &a), &l) in diff.iter_mut().zip(&x).zip(&L) {
        let t = u64::from(a).wrapping_sub(u64::from(l)).wrapping_sub(borrow);
        *d = t as u32;
        borrow = t >> 63;
    }
    // All ones if x is below L, so x stays. Hidden, or the compiler turns
    // the select into a branch on the secret borrow.
    let keep = low::hide(0u32.wrapping_sub(borrow as u32));
    for (d, &a) in diff.iter_mut().zip(&x) {
        *d = (a & keep) | (*d & !keep);
    }
    diff
}

#[cfg(test)]
mod test;
