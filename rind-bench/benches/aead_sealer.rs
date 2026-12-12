//! `aead::Sealer` sealing one 64 KiB message in pieces of each size, against
//! rind's and aws-lc-rs's one-shot seals of the whole message, which the
//! sealer's separate counter-mode and MAC passes trail.

mod common;

use common::{AAD, Buf, Dit, NONCE, Size};

/// The message every row seals.
const LEN: usize = 65536;

/// The sizes of the pieces the sealer takes the message in.
const PIECES: [Size; 6] = [
    Size::new(16, "16B"),
    Size::new(64, "64B"),
    Size::new(256, "256B"),
    Size::new(1350, "1350B"),
    Size::new(16384, "16KB"),
    Size::new(65536, "64KB"),
];

/// A key, the message it seals in place, and the piece size.
struct Seal<K> {
    key: K,
    buf: Buf,
    piece: usize,
}

macro_rules! sealer {
    ($module:ident, $alg:ident, $len:literal) => {
        mod $module {
            use swole::bench;

            use super::*;

            const KEY: [u8; $len] = [0; $len];

            fn rind_seal(piece: Size) -> Dit<Seal<rind::aead::Key>> {
                let key = rind::aead::Key::new(&rind::aead::$alg, &KEY).unwrap();
                Dit::hold(Seal {
                    key,
                    buf: Buf::zeros(LEN),
                    piece: piece.len,
                })
            }

            #[bench(args = PIECES, setup = rind_seal)]
            fn rind(s: &mut Dit<Seal<rind::aead::Key>>) -> rind::aead::Tag {
                let s = &mut **s;
                let nonce = rind::aead::Nonce::assume_unique_for_key(NONCE);
                let mut sealer = rind::aead::Sealer::new(&s.key, nonce, AAD).unwrap();
                for piece in s.buf.chunks_mut(s.piece) {
                    sealer.update(piece).unwrap();
                }
                sealer.finish()
            }

            /// The whole message sealed in one call, which the pieces trail.
            mod one_shot {
                use swole::bench;

                use super::*;

                fn rind_one_shot(_: Size) -> Dit<Seal<rind::aead::Key>> {
                    super::rind_seal(Size::new(LEN, "64KB"))
                }

                #[bench(args = [Size::new(LEN, "64KB")], setup = rind_one_shot)]
                fn rind(s: &mut Dit<Seal<rind::aead::Key>>) -> rind::aead::Tag {
                    let s = &mut **s;
                    let nonce = rind::aead::Nonce::assume_unique_for_key(NONCE);
                    s.key
                        .seal_in_place_separate_tag(nonce, AAD, &mut s.buf)
                        .unwrap()
                }

                fn aws_seal(_: Size) -> Seal<aws_lc_rs::aead::LessSafeKey> {
                    let key =
                        aws_lc_rs::aead::UnboundKey::new(&aws_lc_rs::aead::$alg, &KEY).unwrap();
                    Seal {
                        key: aws_lc_rs::aead::LessSafeKey::new(key),
                        buf: Buf::zeros(LEN),
                        piece: LEN,
                    }
                }

                #[bench(args = [Size::new(LEN, "64KB")], setup = aws_seal)]
                fn aws_lc_rs(s: &mut Seal<aws_lc_rs::aead::LessSafeKey>) -> aws_lc_rs::aead::Tag {
                    s.key
                        .seal_in_place_separate_tag(
                            aws_lc_rs::aead::Nonce::assume_unique_for_key(NONCE),
                            aws_lc_rs::aead::Aad::from(AAD),
                            &mut s.buf,
                        )
                        .unwrap()
                }
            }
        }
    };
}

// `_sealer`, since `aes_gcm.rs`'s and `chacha20poly1305.rs`'s one-shot rows
// hold the plain names' IDs.
sealer!(aes128_gcm_sealer, AES_128_GCM, 16);
sealer!(aes256_gcm_sealer, AES_256_GCM, 32);
sealer!(chacha20poly1305_sealer, CHACHA20_POLY1305, 32);

fn main() {
    swole::main();
}
