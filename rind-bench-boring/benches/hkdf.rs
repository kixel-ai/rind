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
macro_rules! rows {
    ($name:ident, $md:ident, $alg:path, $len:literal) => {
        mod $name {
            use super::*;
            const SECRET: [u8; 32] = [0x5a; 32];
            fn check() -> [u8; $len] {
                let mut expected = [0; 32];
                rind::hkdf::Salt::new(&$alg, b"salt")
                    .extract(&SECRET)
                    .fill(&[b"label"], &mut expected)
                    .unwrap();
                let mut prk = [0; $len];
                let mut len = 0;
                // SAFETY: prk has the digest's size and both inputs are live.
                unsafe {
                    assert_eq!(
                        b::HKDF_extract(
                            prk.as_mut_ptr(),
                            &mut len,
                            b::$md(),
                            SECRET.as_ptr(),
                            32,
                            b"salt".as_ptr(),
                            4
                        ),
                        1
                    )
                }
                assert_eq!(len, $len);
                assert_eq!(expand::boringssl(&prk), expected);
                assert_eq!(extract_expand::boringssl(&prk), expected);
                prk
            }
            mod expand {
                use super::*;
                #[swole::bench(setup = check)]
                pub(super) fn boringssl(prk: &[u8; $len]) -> [u8; 32] {
                    let mut out = [0; 32];
                    // SAFETY: inputs and disjoint output have the given lengths.
                    unsafe {
                        assert_eq!(
                            b::HKDF_expand(
                                out.as_mut_ptr(),
                                32,
                                b::$md(),
                                prk.as_ptr(),
                                prk.len(),
                                b"label".as_ptr(),
                                5
                            ),
                            1
                        )
                    }
                    out
                }
            }
            mod expand_aes_256_gcm_key {
                use super::*;
                fn key(prk: &[u8; $len]) -> aead::Key {
                    aead::Key::new(b::EVP_aead_aes_256_gcm, &expand::boringssl(prk))
                }
                fn setup() -> [u8; $len] {
                    let prk = check();
                    let mut buf = [0; 32];
                    let tag = key(&prk).seal(&[0; 12], b"", &mut buf);
                    let mut expected = [0; 32];
                    let expected_tag =
                        rind::aead::Key::new(&rind::aead::AES_256_GCM, &expand::boringssl(&prk))
                            .unwrap()
                            .seal_in_place_separate_tag(
                                rind::aead::Nonce::assume_unique_for_key([0; 12]),
                                b"",
                                &mut expected,
                            )
                            .unwrap();
                    assert_eq!(buf, expected);
                    assert_eq!(tag, expected_tag.as_ref());
                    key(&prk).open(&[0; 12], b"", &mut buf, &tag);
                    prk
                }
                #[swole::bench(setup = setup)]
                fn boringssl(prk: &[u8; $len]) {
                    std::hint::black_box(key(prk));
                }
            }
            mod extract_expand {
                use super::*;
                #[swole::bench(setup = check)]
                pub(super) fn boringssl(_: &[u8; $len]) -> [u8; 32] {
                    let mut out = [0; 32];
                    // SAFETY: inputs and disjoint output have the given lengths.
                    unsafe {
                        assert_eq!(
                            b::HKDF(
                                out.as_mut_ptr(),
                                32,
                                b::$md(),
                                SECRET.as_ptr(),
                                32,
                                b"salt".as_ptr(),
                                4,
                                b"label".as_ptr(),
                                5
                            ),
                            1
                        )
                    }
                    out
                }
            }
        }
    };
}
#[cfg(unix)]
rows!(hkdf_sha1, EVP_sha1, rind::hkdf::legacy::HKDF_SHA1, 20);
#[cfg(unix)]
rows!(hkdf_sha256, EVP_sha256, rind::hkdf::HKDF_SHA256, 32);
#[cfg(unix)]
rows!(hkdf_sha384, EVP_sha384, rind::hkdf::HKDF_SHA384, 48);
#[cfg(unix)]
rows!(hkdf_sha512, EVP_sha512, rind::hkdf::HKDF_SHA512, 64);
