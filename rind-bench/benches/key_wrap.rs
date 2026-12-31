//! AES-KW and AES-KWP benchmarks for the typed rind API and aws-lc-rs.

use rind_bench_common::{Dit, Size};

const KEYS: [Size; 2] = [Size::new(16, "16B"), Size::new(32, "32B")];

struct Wrap {
    kek: Vec<u8>,
    key: Vec<u8>,
    wrapped: Vec<u8>,
    out: Vec<u8>,
}

macro_rules! rows {
    ($module:ident, $a:ty, $kek_len:literal, $m:ty, $aws_alg:ident, $padded:literal, $unwrap:literal) => {
        mod $module {
            use swole::bench;

            use super::*;

            fn setup_inner(key_size: Size) -> Wrap {
                let kek = vec![0x42u8; $kek_len];
                let key = vec![0x24u8; key_size.len];
                let kek_bytes: <$a as rind::cipher::Algorithm>::KeyBytes =
                    kek.as_slice().try_into().unwrap();
                let typed = rind::key_wrap::AesKek::<$a, $m>::new(&kek_bytes);
                let wrapped_len = if $padded {
                    key.len().next_multiple_of(8) + 8
                } else {
                    key.len() + 8
                };
                let mut wrapped = vec![0u8; wrapped_len];
                typed.wrap_key(&key, &mut wrapped).unwrap();
                Wrap {
                    kek,
                    key,
                    wrapped,
                    out: vec![0u8; wrapped_len.max(key_size.len + 15)],
                }
            }

            fn aws_setup(key_size: Size) -> Wrap {
                setup_inner(key_size)
            }

            #[bench(args = KEYS, setup = aws_setup)]
            fn aws_lc_rs(w: &mut Wrap) {
                use aws_lc_rs::key_wrap::{AES_128, AES_256, AesKek, KeyWrap, KeyWrapPadded};
                let algorithm = if $kek_len == 16 { &AES_128 } else { &AES_256 };
                let kek = AesKek::new(algorithm, &w.kek).unwrap();
                if $padded {
                    if $unwrap {
                        kek.unwrap_with_padding(&w.wrapped, &mut w.out).unwrap();
                    } else {
                        kek.wrap_with_padding(&w.key, &mut w.out).unwrap();
                    }
                } else if $unwrap {
                    kek.unwrap(&w.wrapped, &mut w.out).unwrap();
                } else {
                    kek.wrap(&w.key, &mut w.out).unwrap();
                }
            }

            fn rind_setup(key_size: Size) -> Dit<Wrap> {
                Dit::hold(setup_inner(key_size))
            }

            #[bench(args = KEYS, setup = rind_setup)]
            fn rind(w: &mut Dit<Wrap>) {
                let w = &mut **w;
                let kek_bytes: <$a as rind::cipher::Algorithm>::KeyBytes =
                    w.kek.as_slice().try_into().unwrap();
                let kek = rind::key_wrap::AesKek::<$a, $m>::new(&kek_bytes);
                if $unwrap {
                    kek.unwrap_key(&w.wrapped, &mut w.out[..w.key.len()])
                        .unwrap();
                } else {
                    kek.wrap_key(&w.key, &mut w.wrapped).unwrap();
                }
            }
        }
    };
}

rows!(
    aes128_kw_wrap,
    rind::cipher::Aes128,
    16,
    rind::key_wrap::Kw,
    AES_128,
    false,
    false
);
rows!(
    aes128_kw_unwrap,
    rind::cipher::Aes128,
    16,
    rind::key_wrap::Kw,
    AES_128,
    false,
    true
);
rows!(
    aes128_kwp_wrap,
    rind::cipher::Aes128,
    16,
    rind::key_wrap::Kwp,
    AES_128,
    true,
    false
);
rows!(
    aes128_kwp_unwrap,
    rind::cipher::Aes128,
    16,
    rind::key_wrap::Kwp,
    AES_128,
    true,
    true
);
rows!(
    aes256_kw_wrap,
    rind::cipher::Aes256,
    32,
    rind::key_wrap::Kw,
    AES_256,
    false,
    false
);
rows!(
    aes256_kw_unwrap,
    rind::cipher::Aes256,
    32,
    rind::key_wrap::Kw,
    AES_256,
    false,
    true
);
rows!(
    aes256_kwp_wrap,
    rind::cipher::Aes256,
    32,
    rind::key_wrap::Kwp,
    AES_256,
    true,
    false
);
rows!(
    aes256_kwp_unwrap,
    rind::cipher::Aes256,
    32,
    rind::key_wrap::Kwp,
    AES_256,
    true,
    true
);

fn main() {
    swole::main();
}
