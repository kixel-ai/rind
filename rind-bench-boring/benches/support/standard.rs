macro_rules! standard {
    ($seal:ident,$open:ident,$alg:ident,$md:ident,$len:literal,$rows:ident) => {
        mod $seal {
            use rind_bench_common::{Aead, Buf, NONCE, $rows};

            use super::*;
            type Input = (aead::Key, Aead, Buf);
            pub(super) fn key() -> aead::Key {
                aead::Key::new(b::$md, std::hint::black_box(&[0; $len]))
            }
            pub(super) fn setup(row: Aead) -> Input {
                let mut input = (key(), row, row.size.zeros());
                let mut expected = row.size.zeros();
                let tag = rind::aead::Key::new(&rind::aead::$alg, &[0; $len])
                    .unwrap()
                    .seal_in_place_separate_tag(
                        rind::aead::Nonce::assume_unique_for_key(NONCE),
                        &[row.aad],
                        &mut expected,
                    )
                    .unwrap();
                assert_eq!(boringssl(&mut input), tag.as_ref());
                assert_eq!(input.2, expected);
                input.2.fill(0);
                input
            }
            #[swole::bench(args = $rows, setup = setup)]
            fn boringssl((key, row, buf): &mut Input) -> [u8; 16] {
                key.seal(std::hint::black_box(&NONCE), row.aad, buf)
            }
            mod boringssl {
                fn check() {
                    super::setup(rind_bench_common::AEAD_ROWS[0]);
                }
                #[swole::bench(setup = check)]
                fn key(_: &()) {
                    std::hint::black_box(super::key());
                }
            }
        }
        mod $open {
            use rind_bench_common::{Aead, NONCE, Open, restore, $rows};

            use super::*;
            type Input = Open<(aead::Key, [u8; 16])>;
            fn setup(row: Aead) -> Input {
                let mut input = Open::new(row, &rind::aead::$alg, &[0; $len], |tag| {
                    ($seal::key(), tag)
                });
                restore(&mut input);
                boringssl(&mut input);
                assert!(input.parts().2.iter().all(|&x| x == 0));
                input
            }
            #[swole::bench(args = $rows, setup = setup, before = restore)]
            fn boringssl(input: &mut Input) {
                let aad = input.aad;
                let ((key, tag), _, buf) = input.parts();
                key.open(std::hint::black_box(&NONCE), aad, buf, tag);
            }
        }
    };
}
