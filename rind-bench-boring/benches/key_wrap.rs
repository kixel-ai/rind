#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[path = "support/aes.rs"]
mod aes;
#[cfg(unix)]
macro_rules! rows {
    ($name:ident,$rind_alg:ty,$alg:ident,$len:literal,$mode:ty,$padded:literal,$unwrap:literal) => {
        mod $name {
            use rind_bench_common::Size;

            use super::*;
            const KEYS: [Size; 2] = [Size::new(16, "16B"), Size::new(32, "32B")];
            const KEK: [u8; $len] = [0x42; $len];
            type Input = (Vec<u8>, Vec<u8>);
            fn setup(size: Size) -> Input {
                let key = vec![0x24; size.len];
                let mut wrapped = vec![0; size.len + 8];
                rind::key_wrap::AesKek::<$rind_alg, $mode>::new(&KEK)
                    .wrap_key(&key, &mut wrapped)
                    .unwrap();
                let (input, expected) = if $unwrap {
                    (wrapped, key)
                } else {
                    (key, wrapped)
                };
                let mut data = (input, vec![0; size.len + 15]);
                let n = boringssl(&mut data);
                assert_eq!(data.1[..n], expected);
                data
            }
            #[swole::bench(args = KEYS, setup = setup)]
            fn boringssl((input, out): &mut Input) -> usize {
                let key = aes::schedule(std::hint::black_box(&KEK), $unwrap);
                // SAFETY: output holds the key plus maximum padding and wrap overhead.
                unsafe {
                    if $padded {
                        let f = if $unwrap {
                            b::AES_unwrap_key_padded
                        } else {
                            b::AES_wrap_key_padded
                        };
                        let mut n = 0;
                        assert_eq!(
                            f(
                                &*key,
                                out.as_mut_ptr(),
                                &mut n,
                                out.len(),
                                input.as_ptr(),
                                input.len()
                            ),
                            1
                        );
                        n
                    } else {
                        let f = if $unwrap {
                            b::AES_unwrap_key
                        } else {
                            b::AES_wrap_key
                        };
                        f(
                            &*key,
                            std::ptr::null(),
                            out.as_mut_ptr(),
                            input.as_ptr(),
                            input.len(),
                        )
                        .try_into()
                        .unwrap()
                    }
                }
            }
        }
    };
}
#[cfg(unix)]
rows!(
    aes128_kw_wrap,
    rind::cipher::Aes128,
    AES_128,
    16,
    rind::key_wrap::Kw,
    false,
    false
);
#[cfg(unix)]
rows!(
    aes128_kw_unwrap,
    rind::cipher::Aes128,
    AES_128,
    16,
    rind::key_wrap::Kw,
    false,
    true
);
#[cfg(unix)]
rows!(
    aes128_kwp_wrap,
    rind::cipher::Aes128,
    AES_128,
    16,
    rind::key_wrap::Kwp,
    true,
    false
);
#[cfg(unix)]
rows!(
    aes128_kwp_unwrap,
    rind::cipher::Aes128,
    AES_128,
    16,
    rind::key_wrap::Kwp,
    true,
    true
);
#[cfg(unix)]
rows!(
    aes256_kw_wrap,
    rind::cipher::Aes256,
    AES_256,
    32,
    rind::key_wrap::Kw,
    false,
    false
);
#[cfg(unix)]
rows!(
    aes256_kw_unwrap,
    rind::cipher::Aes256,
    AES_256,
    32,
    rind::key_wrap::Kw,
    false,
    true
);
#[cfg(unix)]
rows!(
    aes256_kwp_wrap,
    rind::cipher::Aes256,
    AES_256,
    32,
    rind::key_wrap::Kwp,
    true,
    false
);
#[cfg(unix)]
rows!(
    aes256_kwp_unwrap,
    rind::cipher::Aes256,
    AES_256,
    32,
    rind::key_wrap::Kwp,
    true,
    true
);
