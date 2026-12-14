// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Arithmetic modulo 2^448 - 2^224 - 1. fiat-crypto proves the Solinas
//! operations and their limb bounds. The OpenSSL products restore the
//! same bounds. Leave sums and differences loose until the next product,
//! which carries them for free.

#[cfg_attr(rind_limb = "64", path = "generic/fiat/p448_solinas_64.rs")]
#[cfg_attr(rind_limb = "32", path = "generic/fiat/p448_solinas_32.rs")]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "fiat-crypto's generated code indexes fixed arrays at in-bounds offsets"
)]
mod fiat;
#[cfg(rind_limb = "64")]
mod openssl;

use fiat::fiat_p448_loose_field_element as Loose;
pub(crate) use fiat::fiat_p448_tight_field_element as Field;
use fiat::*;

#[cfg(rind_limb = "64")]
const LIMBS: usize = 8;
#[cfg(rind_limb = "32")]
const LIMBS: usize = 16;

impl Field {
    pub(crate) const ZERO: Self = Self([0; LIMBS]);

    pub(crate) const fn small(n: u16) -> Self {
        let mut x = Self::ZERO;
        x.0[0] = n as _;
        x
    }

    /// RFC 7748 section 5 accepts every 448-bit u. Even p through 2^448-1
    /// fit the tight bounds and reduce on serialization.
    pub(crate) fn decode(bytes: &[u8; 56]) -> Self {
        let mut x = Self::ZERO;
        fiat_p448_from_bytes(&mut x, bytes);
        x
    }

    pub(crate) fn encode(self) -> [u8; 56] {
        let mut bytes = [0; 56];
        fiat_p448_to_bytes(&mut bytes, &self);
        bytes
    }

    pub(crate) fn select(a: Self, b: Self, bit: u8) -> Self {
        let mut x = Self::ZERO;
        fiat_p448_selectznz(&mut x.0, bit, &a.0, &b.0);
        x
    }

    pub(crate) fn add(self, rhs: Self) -> Loose {
        let mut sum = Loose([0; LIMBS]);
        fiat_p448_add(&mut sum, &self, &rhs);
        sum
    }

    pub(crate) fn sub(self, rhs: Self) -> Loose {
        let mut diff = Loose([0; LIMBS]);
        fiat_p448_sub(&mut diff, &self, &rhs);
        diff
    }

    /// AA + 39081 E in the X448 doubling step. For radix R, split
    /// each product at R and fold the last carry into limbs 0 and
    /// LIMBS/2 since 2^448 = 1 + 2^224 mod p. Each high part is at
    /// most 3 * 39081, so even the middle limb stays below 3R:
    /// R + (R - 1) + 2 * 3 * 39081 < 3R for both radices.
    pub(crate) fn add_a24(self, e: Loose) -> Loose {
        #[cfg(rind_limb = "64")]
        type Wide = u128;
        #[cfg(rind_limb = "32")]
        type Wide = u64;
        const BITS: usize = 448 / LIMBS;
        let mut sum = self.loose();
        let mut carry = 0;
        for (out, limb) in sum.0.iter_mut().zip(e.0) {
            let product = Wide::from(limb).wrapping_mul(39081);
            *out = out
                .wrapping_add((product & ((1 << BITS) - 1)) as _)
                .wrapping_add(carry);
            carry = (product >> BITS) as _;
        }
        sum.0[0] = sum.0[0].wrapping_add(carry);
        sum.0[LIMBS / 2] = sum.0[LIMBS / 2].wrapping_add(carry);
        sum
    }

    pub(crate) fn loose(self) -> Loose {
        let mut x = Loose([0; LIMBS]);
        fiat_p448_relax(&mut x, &self);
        x
    }

    pub(crate) fn mul(self, rhs: Self) -> Self {
        self.loose().mul(rhs.loose())
    }

    fn squares(mut self, n: usize) -> Self {
        for _ in 0..n {
            self = self.loose().square();
        }
        self
    }

    /// x^((p-3)/4). Each xN is x^(2^N-1), so the last product's
    /// exponent is (2^223-1) * 2^223 + 2^222-1.
    pub(crate) fn inverse_sqrt(self) -> Self {
        let x2 = self.squares(1).mul(self);
        let x3 = x2.squares(1).mul(self);
        let x6 = x3.squares(3).mul(x3);
        let x12 = x6.squares(6).mul(x6);
        let x24 = x12.squares(12).mul(x12);
        let x48 = x24.squares(24).mul(x24);
        let x54 = x48.squares(6).mul(x6);
        let x55 = x54.squares(1).mul(self);
        let x110 = x55.squares(55).mul(x55);
        let x111 = x110.squares(1).mul(self);
        let x222 = x111.squares(111).mul(x111);
        let x223 = x222.squares(1).mul(self);
        x223.squares(223).mul(x222)
    }

    /// Fermat's x^(p-2), mapping zero to zero.
    pub(crate) fn invert(self) -> Self {
        self.inverse_sqrt().squares(2).mul(self)
    }
}

#[cfg(rind_limb = "64")]
impl Loose {
    pub(crate) fn mul(self, rhs: Self) -> Field {
        openssl::mul(self, rhs)
    }

    pub(crate) fn square(self) -> Field {
        openssl::square(self)
    }
}

#[cfg(rind_limb = "32")]
impl Loose {
    pub(crate) fn mul(self, rhs: Self) -> Field {
        let mut x = Field::ZERO;
        fiat_p448_carry_mul(&mut x, &self, &rhs);
        x
    }

    pub(crate) fn square(self) -> Field {
        let mut x = Field::ZERO;
        fiat_p448_carry_square(&mut x, &self);
        x
    }
}

impl Loose {
    /// Restores the tight bounds without a product, for a sum or difference
    /// that feeds another.
    pub(crate) fn carry(self) -> Field {
        let mut x = Field::ZERO;
        fiat_p448_carry(&mut x, &self);
        x
    }
}

impl Field {
    pub(crate) fn canonical(bytes: &[u8; 56]) -> Option<Self> {
        let x = Self::decode(bytes);
        (x.encode() == *bytes).then_some(x)
    }

    pub(crate) fn neg(self) -> Self {
        let mut neg = Loose([0; LIMBS]);
        fiat_p448_opp(&mut neg, &self);
        neg.carry()
    }

    pub(crate) fn ct_eq(self, other: Self) -> u64 {
        super::ct_equal_word(&self.encode(), &other.encode())
    }

    pub(crate) fn is_zero(self) -> u64 {
        self.ct_eq(Self::ZERO)
    }

    /// A square root of u/v and whether it is one, from RFC 8032 section
    /// 5.2.3's single exponentiation: u^3 v (u^5 v^3)^((p-3)/4).
    pub(crate) fn sqrt_ratio(u: Self, v: Self) -> (Self, u64) {
        let u2 = u.mul(u);
        let u3 = u2.mul(u);
        let v3 = v.mul(v).mul(v);
        let root = u3.mul(v).mul(u3.mul(u2).mul(v3).inverse_sqrt());
        (root, v.mul(root.mul(root)).ct_eq(u))
    }
}

#[cfg(test)]
mod test;
