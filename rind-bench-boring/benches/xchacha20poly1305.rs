// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[path = "support/aead.rs"]
mod aead;
#[cfg(unix)]
fn key() -> aead::Key {
    aead::Key::new(b::EVP_aead_xchacha20_poly1305, &[0; 32])
}
#[cfg(unix)]
mod xchacha20poly1305 {
    mod boringssl {
        fn check() {
            super::setup(rind_bench_common::AEAD_ROWS[0]);
        }
        #[swole::bench(setup = check)]
        fn key(_: &()) {
            std::hint::black_box(crate::key());
        }
    }
    use rind_bench_common::{AEAD_ROWS, Aead};

    use super::*;
    type Input = (aead::Key, Aead, Vec<u8>);
    fn setup(row: Aead) -> Input {
        let mut input = (key(), row, vec![0; row.len()]);
        let (nonce, tag) = boringssl(&mut input);
        input.2.extend(tag);
        assert_eq!(
            rind::aead::RandomizedNonceKey::new(&[0; 32])
                .open_in_place(nonce.into(), row.aad, &mut input.2)
                .unwrap(),
            vec![0; row.len()]
        );
        input.2.truncate(row.len());
        input
    }
    #[swole::bench(args = AEAD_ROWS, setup = setup)]
    fn boringssl((key, row, buf): &mut Input) -> ([u8; 24], [u8; 16]) {
        let mut nonce = [0; 24];
        rind::rand::fill(&mut nonce).unwrap();
        (nonce, key.seal(&nonce, row.aad, buf))
    }
}
#[cfg(unix)]
mod xchacha20poly1305_open {
    use rind_bench_common::{AEAD_ROWS, Aead, Open, restore};

    use super::*;
    type Input = Open<(aead::Key, rind::aead::RandomNonce)>;
    fn setup(row: Aead) -> Input {
        let mut input = Open::randomized(row, &[0; 32], |_, nonce| (key(), nonce));
        restore(&mut input);
        boringssl(&mut input);
        assert!(input.parts().2[..row.len()].iter().all(|&x| x == 0));
        input
    }
    #[swole::bench(args = AEAD_ROWS, setup = setup, before = restore)]
    fn boringssl(input: &mut Input) {
        let aad = input.aad;
        let ((key, nonce), _, buf) = input.parts();
        let (buf, tag) = buf.split_last_chunk_mut::<16>().unwrap();
        key.open(nonce.as_ref(), aad, buf, tag);
    }
}
