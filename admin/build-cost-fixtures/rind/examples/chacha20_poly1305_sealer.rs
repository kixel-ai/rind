//! Seals with ChaCha20-Poly1305 alone, for `admin/linked-aead` to check that
//! the program links no AES code.
use std::hint::black_box;

use rind::aead::{ChaCha20Poly1305, Key, Nonce, Sealer};

fn main() {
    let key = Key::<ChaCha20Poly1305>::new(black_box(&[0x42; 32]));
    let nonce = Nonce::assume_unique_for_key([0; 12]);
    let mut sealer = Sealer::new(&key, nonce, &[b"build", b"cost"]).unwrap();
    let mut piece = black_box([0; 1024]);
    sealer.update(&mut piece).unwrap();
    black_box((sealer.finish().as_ref(), piece));
}
