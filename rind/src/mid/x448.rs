// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use crate::error::{Error, KeyFormatError};
use crate::low::{Entry, ct, ct_equal, curve448, p448::Field};
use crate::mid::rng::{RandomSource, SystemRandom};

/// The agreement API wipes this key and the shared secret on drop.
pub(crate) struct PrivateKey([u8; 56]);
/// Holds the peer's u-coordinate decoded, so each agreement reuses it,
/// and its bytes as given, for serialization.
#[derive(Clone)]
pub(crate) struct PublicKey {
    bytes: [u8; 56],
    u: Field,
}
pub(crate) struct SharedSecret(pub(crate) [u8; 56]);

impl PrivateKey {
    pub(crate) fn from_bytes(bytes: &[u8]) -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        Ok(Self(ct::into_secret(
            bytes.try_into().map_err(|_| KeyFormatError::WrongLength)?,
        )))
    }

    pub(crate) fn new_random() -> Result<Self, Error> {
        let _entry = Entry::new_secret();
        let mut bytes = [0; 56];
        SystemRandom.fill(&mut bytes)?;
        Ok(Self(ct::into_secret(bytes)))
    }

    pub(crate) fn secret_bytes(&self) -> [u8; 56] {
        self.0
    }

    pub(crate) fn public_key(&self) -> PublicKey {
        let _entry = Entry::new_secret();
        let (x, y, _) = curve448::x448_base_mul(&self.clamped());
        // RFC 7748 §4.2. The projective scale cancels in (Y/X)².
        // For 4L the identity has X = 0 and invert(0) returns zero.
        PublicKey::from_array(ct::into_public(y.mul(x.invert()).loose().square().encode()))
    }

    pub(crate) fn diffie_hellman(&self, peer: &PublicKey) -> Result<SharedSecret, Error> {
        let _entry = Entry::new_secret();
        let shared = self.multiply(peer.u);
        if ct_equal(&shared, &[0; 56]) {
            return Err(KeyFormatError::SmallOrder.into());
        }
        Ok(SharedSecret(shared))
    }

    /// RFC 7748 section 5. Clamp only this copy so serialization keeps
    /// the original scalar (RFC 9180 erratum 7121).
    fn clamped(&self) -> [u8; 56] {
        let mut scalar = self.0;
        scalar[0] &= 252;
        scalar[55] |= 128;
        scalar
    }

    fn multiply(&self, u: Field) -> [u8; 56] {
        let scalar = self.clamped();

        let one = Field::small(1);
        let (mut x2, mut z2) = (one, Field::ZERO);
        let (mut x3, mut z3) = (u, one);
        let mut swap = 0;
        for byte in scalar.iter().rev() {
            for i in (0..8).rev() {
                let bit = (byte >> i) & 1;
                (x2, x3) = swap_if(x2, x3, swap ^ bit);
                (z2, z3) = swap_if(z2, z3, swap ^ bit);
                swap = bit;

                let a = x2.add(z2);
                let aa = a.square();
                let b = x2.sub(z2);
                let bb = b.square();
                let e = aa.sub(bb);
                let da = x3.sub(z3).mul(a);
                let cb = x3.add(z3).mul(b);
                x3 = da.add(cb).square();
                z3 = u.mul(da.sub(cb).square());
                x2 = aa.mul(bb);
                // AA + (A-2)/4 * E, with A = 156326.
                z2 = e.mul(aa.add_a24(e));
            }
        }
        // The low scalar bit is zero, so the final swap is the identity.
        x2.mul(z2.invert()).encode()
    }
}

fn swap_if(a: Field, b: Field, bit: u8) -> (Field, Field) {
    (Field::select(a, b, bit), Field::select(b, a, bit))
}

impl PublicKey {
    pub(crate) fn try_from_slice(bytes: &[u8]) -> Result<Self, Error> {
        let bytes = bytes.try_into().map_err(|_| KeyFormatError::WrongLength)?;
        Ok(Self::from_array(bytes))
    }

    /// RFC 7748 takes every 56 bytes, so this cannot fail.
    fn from_array(bytes: [u8; 56]) -> Self {
        let _entry = Entry::new_public();
        Self {
            bytes,
            u: Field::decode(&bytes),
        }
    }

    pub(crate) fn as_bytes(&self) -> [u8; 56] {
        self.bytes
    }
}

#[cfg(test)]
mod test;
