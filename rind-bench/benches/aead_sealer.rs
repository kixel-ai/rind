//! `aead::Sealer` sealing one 16 KiB message, a full TLS record, in pieces of
//! each size. `aes_gcm.rs`'s and `chacha20poly1305.rs`'s `16KB` rows time the
//! one-shot seals of the same message, which the sealer's separate
//! counter-mode and MAC passes trail.

use std::hint::black_box;

use rind_bench_common::{AAD, Buf, Dit, NONCE, Size};

/// The message every row seals.
const LEN: usize = 16384;

/// The sizes of the pieces the sealer takes the message in.
const PIECES: [Size; 5] = [
    Size::new(16, "16B"),
    Size::new(64, "64B"),
    Size::new(256, "256B"),
    Size::new(1350, "1350B"),
    Size::new(16384, "16KB"),
];

/// A key, the message it seals in place, and the piece size.
struct Seal<A: rind::aead::Algorithm> {
    key: rind::aead::Key<A>,
    buf: Buf,
    piece: usize,
}

macro_rules! sealer {
    ($module:ident, $alg:ident, $len:literal) => {
        mod $module {
            use swole::bench;

            use super::*;

            const KEY: [u8; $len] = [0; $len];

            fn rind_seal(piece: Size) -> Dit<Seal<rind::aead::$alg>> {
                let key = rind::aead::Key::new(&KEY);
                Dit::hold(Seal {
                    key,
                    buf: Buf::zeros(LEN),
                    piece: piece.len,
                })
            }

            #[bench(args = PIECES, setup = rind_seal)]
            fn rind(s: &mut Dit<Seal<rind::aead::$alg>>) {
                let s = &mut **s;
                let nonce = rind::aead::Nonce::assume_unique_for_key(*black_box(&NONCE));
                let mut sealer = rind::aead::Sealer::new(&s.key, nonce, &[AAD]).unwrap();
                for piece in s.buf.chunks_mut(s.piece) {
                    sealer.update(piece).unwrap();
                }
                let _ = black_box(sealer.finish());
            }
        }
    };
}

// `_sealer`, since the one-shot rows hold the plain names' IDs.
sealer!(aes128_gcm_sealer, Aes128Gcm, 16);
sealer!(aes256_gcm_sealer, Aes256Gcm, 32);
sealer!(chacha20poly1305_sealer, ChaCha20Poly1305, 32);

fn main() {
    swole::main();
}
