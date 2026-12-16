// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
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
    ($name:ident,$alg:ident,$len:literal,$mode:ident,$unwrap:literal) => {
        mod $name {
            use rind::key_wrap::*;
            use rind_bench_common::Size;

            use super::*;
            const KEYS: [Size; 2] = [Size::new(16, "16B"), Size::new(32, "32B")];
            const KEK: [u8; $len] = [0x42; $len];
            type Input = (Vec<u8>, Vec<u8>);
            fn setup(size: Size) -> Input {
                let key = vec![0x24; size.len];
                let mut wrapped = vec![0; size.len + 8];
                AesKek::new(&$alg, &KEK)
                    .unwrap()
                    .wrap_key(Mode::$mode, &key, &mut wrapped)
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
                let key = aes::schedule(&KEK, $unwrap);
                // SAFETY: output holds the key plus maximum padding and wrap overhead.
                unsafe {
                    if matches!(Mode::$mode, Mode::Kwp) {
                        let f = if $unwrap {
                            b::AES_unwrap_key_padded
                        } else {
                            b::AES_wrap_key_padded
                        };
                        let mut n = 0;
                        assert_eq!(
                            f(
                                &key,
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
                            &key,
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
rows!(aes128_kw_wrap, AES_128, 16, Kw, false);
#[cfg(unix)]
rows!(aes128_kw_unwrap, AES_128, 16, Kw, true);
#[cfg(unix)]
rows!(aes128_kwp_wrap, AES_128, 16, Kwp, false);
#[cfg(unix)]
rows!(aes128_kwp_unwrap, AES_128, 16, Kwp, true);
#[cfg(unix)]
rows!(aes256_kw_wrap, AES_256, 32, Kw, false);
#[cfg(unix)]
rows!(aes256_kw_unwrap, AES_256, 32, Kw, true);
#[cfg(unix)]
rows!(aes256_kwp_wrap, AES_256, 32, Kwp, false);
#[cfg(unix)]
rows!(aes256_kwp_unwrap, AES_256, 32, Kwp, true);
