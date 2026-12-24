// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

// Valgrind hides SHA3. Exercise the same row schedule directly with secret
// noise, and compare its cached transpose against decoding the public key.
#[cfg(rind_backend = "aarch64")]
#[test]
fn interleaved_keygen() {
    let sigma = low::ct::into_secret([0x5a; 32]);
    let (ek, _) = DecapKey::<MlKem768>::kpke_keygen_interleaved(&[0xa5; 32], &sigma);
    let mut hash = sha3::Sha3_256Context::new();
    hash.update(ek.as_bytes());
    assert!(ek.hashed);
    assert_eq!(ek.h_ek, hash.finish());
    let cached = ek.decoded.as_ref().unwrap();
    let decoded = Decoded::<MlKem768>::new(ek.as_bytes());
    for (a, b) in cached
        .transpose_a_hat
        .0
        .iter()
        .zip(&decoded.transpose_a_hat.0)
    {
        assert_eq!(a.0, b.0);
    }
}

/// FIPS 203's `SamplePolyCBD_eta(PRF_eta(sigma, nonce))` as it is written: a
/// sponge for each polynomial, and each coefficient a bit at a time.
fn spec_cbd(eta: usize, sigma: &[u8; 32], nonce: u8) -> [i16; N] {
    let mut sponge = sha3::Shake256Sponge::new();
    sponge.absorb(sigma);
    sponge.absorb(&[nonce]);
    let mut bytes = vec![0; 64 * eta];
    sponge.finish().squeeze(&mut bytes);
    let bit = |i: usize| i16::from(bytes[i / 8] >> (i % 8) & 1);
    let sum = |from: usize| (from..from + eta).map(bit).sum::<i16>();
    core::array::from_fn(|i| sum(2 * i * eta) - sum(2 * i * eta + eta))
}

// The parameter sets sample few of these counts, but the sampler takes any up
// to ML-KEM-1024's nine, all in one of its slices or shared among them.
#[test]
fn noise_matches_the_spec_for_every_count() {
    let _entry = low::Entry::new_secret();
    let sigma = core::array::from_fn(|i| (i * 7 + 3) as u8);
    let first = 2;
    for eta in [2, 3] {
        let want: [_; 9] = core::array::from_fn(|n| spec_cbd(eta, &sigma, first + n as u8));
        for total in 0..=want.len() {
            for (a, b) in [(total, 0), (0, total), (0, 0), (total / 3, total / 3)] {
                let mut polys = [Poly([0; N]); 9];
                let (a_out, rest) = polys[..total].split_at_mut(a);
                let (b_out, c_out) = rest.split_at_mut(b);
                sample_poly_cbd(eta, &sigma, first, a_out, b_out, c_out);
                for (got, want) in polys[..total].iter().zip(&want) {
                    assert_eq!(got.0, *want, "eta {eta}, {a} + {b} of {total}");
                }
            }
        }
    }
}
