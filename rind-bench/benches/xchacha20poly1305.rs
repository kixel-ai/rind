use std::hint::black_box;

use rind_bench_common::{AEAD_ROWS, Aead, Dit};

/// Each seal draws a fresh random nonce, as a randomized-nonce key must.
const KEY: [u8; 32] = [0; 32];

fn test_rc_chacha(key: &chacha20poly1305::XChaCha20Poly1305, aad: &[u8], buf: &mut [u8]) {
    use chacha20poly1305::AeadInOut;
    let mut nonce = [0u8; 24];
    rind::rand::fill(&mut nonce).unwrap();
    let nonce = &nonce;
    let tag = key
        .encrypt_inout_detached(nonce.into(), aad, buf.into())
        .unwrap();
    black_box(tag);
}

fn test_rind_chacha(
    key: &rind::aead::RandomizedNonceKey,
    aad: &[u8],
    buf: &mut Vec<u8>,
    len: usize,
) {
    // Drops the last iteration's tag; the capacity holds the next one.
    buf.truncate(len);
    let _ = black_box(key.seal_in_place_append_tag(&[aad], buf).unwrap());
}

/// A key and the buffer it seals in place each call: the same buffer, so a
/// call times the cipher alone, without an allocation or a copy of the
/// input. Its room for rind's appended tag keeps sealing from reallocating.
/// A `Vec`, which rind appends to, so unlike a `rind_bench_common::Buf` it starts wherever
/// the allocator puts it.
struct Seal<K> {
    key: K,
    aad: &'static [u8],
    buf: Vec<u8>,
}

impl<K> Seal<K> {
    fn new(key: K, row: Aead) -> Self {
        let mut buf = Vec::with_capacity(row.len() + 16);
        buf.resize(row.len(), 0);
        Self {
            key,
            aad: row.aad,
            buf,
        }
    }
}

mod xchacha20poly1305 {
    mod rind {
        #[swole::bench(setup = rind_bench_common::dit)]
        fn key(_: &rind_bench_common::Dit<()>) {
            std::hint::black_box(::rind::aead::RandomizedNonceKey::new(std::hint::black_box(
                &super::KEY,
            )));
        }
    }
    use swole::bench;

    use super::*;

    fn rustcrypto_seal(row: Aead) -> Seal<chacha20poly1305::XChaCha20Poly1305> {
        use chacha20poly1305::KeyInit;
        Seal::new(
            chacha20poly1305::XChaCha20Poly1305::new_from_slice(&KEY).unwrap(),
            row,
        )
    }

    #[bench(args = AEAD_ROWS, setup = rustcrypto_seal)]
    fn rustcrypto(s: &mut Seal<chacha20poly1305::XChaCha20Poly1305>) {
        test_rc_chacha(&s.key, s.aad, &mut s.buf);
    }

    fn rind_seal(row: Aead) -> Dit<(Seal<::rind::aead::RandomizedNonceKey>, usize)> {
        let key = ::rind::aead::RandomizedNonceKey::new(&KEY);
        Dit::hold((Seal::new(key, row), row.len()))
    }

    #[bench(args = AEAD_ROWS, setup = rind_seal)]
    fn rind(s: &mut Dit<(Seal<::rind::aead::RandomizedNonceKey>, usize)>) {
        let (s, len) = &mut **s;
        test_rind_chacha(&s.key, s.aad, &mut s.buf, *len);
    }

    #[cfg(graviola)]
    fn graviola_seal(row: Aead) -> Seal<(graviola::aead::XChaCha20Poly1305, [u8; 16])> {
        Seal::new((graviola::aead::XChaCha20Poly1305::new(KEY), [0; 16]), row)
    }

    #[cfg(graviola)]
    #[bench(args = AEAD_ROWS, setup = graviola_seal)]
    fn graviola(s: &mut Seal<(graviola::aead::XChaCha20Poly1305, [u8; 16])>) {
        let (key, tag) = &mut s.key;
        let mut nonce = [0u8; 24];
        ::rind::rand::fill(&mut nonce).unwrap();
        key.encrypt(&nonce, s.aad, &mut s.buf, tag);
        black_box(*tag);
    }

    /// libcrux seals out of place, appending the tag.
    fn libcrux_seal(row: Aead) -> Seal<Vec<u8>> {
        Seal::new(vec![0; row.len() + 16], row)
    }

    #[bench(args = AEAD_ROWS, setup = libcrux_seal)]
    fn libcrux(s: &mut Seal<Vec<u8>>) {
        use libcrux_chacha20poly1305::xchacha20_poly1305::encrypt;
        let mut nonce = [0u8; 24];
        ::rind::rand::fill(&mut nonce).unwrap();
        encrypt(&KEY, &s.buf, &mut s.key, s.aad, &nonce).unwrap();
    }
}

mod xchacha20poly1305_open {
    use rind_bench_common::{Open, restore_dit};

    use super::*;

    type Input = Dit<Open<(rind::aead::RandomizedNonceKey, rind::aead::RandomNonce)>>;

    fn setup(row: Aead) -> Input {
        Dit::hold(Open::randomized(row, &KEY, |key, nonce| (key, nonce)))
    }

    #[swole::bench(args = AEAD_ROWS, setup = setup, before = restore_dit)]
    fn rind(input: &mut Input) {
        let aad = input.aad;
        let ((key, nonce), _, buf) = input.parts();
        key.open_in_place(nonce.as_bytes(), &[aad], buf).unwrap();
    }
}

fn main() {
    swole::main();
}
