//! A 32-byte key for one label, from a PRK extracted once: what a QUIC token
//! or an e2ee track key derives from a long-lived secret.

mod common;
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

use common::{Dit, dit};

const SECRET: [u8; 32] = [0x5a; 32];
const INFO: [&[u8]; 1] = [b"label"];

struct Len(usize);

impl aws_lc_rs::hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}

impl ring::hkdf::KeyType for Len {
    fn len(&self) -> usize {
        self.0
    }
}

// verified-garbage has no HKDF, so this is RFC 5869 over its HMAC, as rind's
// glue would run it.
fn vg_expand<V: verified_garbage::hmac::HmacHash>(prk: &[u8], info: &[u8], out: &mut [u8]) {
    let mut previous: Option<V::Output> = None;
    for (counter, chunk) in (1u8..).zip(out.chunks_mut(V::OUTPUT_SIZE)) {
        let mut ctx = verified_garbage::hmac::Hmac::<V>::new(prk);
        if let Some(previous) = &previous {
            ctx.update(previous.as_ref());
        }
        ctx.update(info);
        ctx.update(&[counter]);
        let block = ctx.finalize();
        chunk.copy_from_slice(&block.as_ref()[..chunk.len()]);
        previous = Some(block);
    }
}

fn vg_extract_expand<V: verified_garbage::hmac::HmacHash>(out: &mut [u8]) {
    let prk = verified_garbage::hmac::Hmac::<V>::mac(b"salt", &SECRET);
    vg_expand::<V>(prk.as_ref(), INFO[0], out);
}

/// OpenSSL's HKDF over `digest` using a fetched `EVP_KDF` and reused
/// `EVP_KDF_CTX`, verified against `expected` on two consecutive calls.
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
fn openssl_hkdf(
    digest: &std::ffi::CStr,
    expand_only: bool,
    key: &[u8],
    expected: &[u8; 32],
) -> ossl_evp::Hkdf {
    let salt = (!expand_only).then_some(b"salt".as_slice());
    let mut kdf = ossl_evp::Hkdf::new(digest, expand_only, salt, key, INFO[0]);
    assert_eq!(kdf.derive::<32>(), *expected);
    assert_eq!(kdf.derive::<32>(), *expected);
    kdf
}

/// One hash's rows. `$hkdf` names the ring and aws-lc-rs algorithm, `$hmac`
/// aws-lc-rs's HMAC over the same hash, and `$md` OpenSSL's digest;
/// libcrux's rows, where it has the hash, take its algorithm and PRK length.
macro_rules! rows {
    (
        $hkdf:ident, $hmac:ident, $rind:path, $rustcrypto:ty, $vg:ty, $digest:literal
        $(, libcrux($libcrux:ident, $prk_len:literal))?
    ) => {
        // aws-lc-rs extracts lazily, inside each expansion, so extraction is
        // timed with one expansion after it.
        mod extract_expand {
            use super::*;
            use swole::bench;

            #[bench]
            fn ring() -> [u8; 32] {
                let mut out = [0u8; 32];
                ring::hkdf::Salt::new(ring::hkdf::$hkdf, b"salt")
                    .extract(&SECRET)
                    .expand(&INFO, Len(32))
                    .unwrap()
                    .fill(&mut out)
                    .unwrap();
                out
            }

            #[bench]
            fn aws_lc_rs() -> [u8; 32] {
                let mut out = [0u8; 32];
                aws_lc_rs::hkdf::Salt::new(aws_lc_rs::hkdf::$hkdf, b"salt")
                    .extract(&SECRET)
                    .expand(&INFO, Len(32))
                    .unwrap()
                    .fill(&mut out)
                    .unwrap();
                out
            }


            #[bench(setup = dit)]
            fn rind(_: &Dit<()>) -> [u8; 32] {
                let mut out = [0u8; 32];
                rind::hkdf::Salt::new(&$rind, b"salt")
                    .extract(&SECRET)
                    .fill(&INFO, &mut out)
                    .unwrap();
                out
            }

            #[bench]
            fn rustcrypto() -> [u8; 32] {
                let mut out = [0u8; 32];
                hkdf::GenericHkdf::<$rustcrypto>::new(Some(b"salt"), &SECRET)
                    .expand(INFO[0], &mut out)
                    .unwrap();
                out
            }

            $(
                #[bench]
                fn libcrux() -> [u8; 32] {
                    let mut out = [0u8; 32];
                    libcrux_hkdf::hkdf(
                        libcrux_hkdf::Algorithm::$libcrux,
                        &mut out,
                        b"salt",
                        &SECRET,
                        INFO[0],
                    )
                    .unwrap();
                    out
                }
            )?

            /// Checks verified-garbage derives the key rind does.
            fn vg_checked() {
                let mut expected = [0u8; 32];
                rind::hkdf::Salt::new(&$rind, b"salt")
                    .extract(&SECRET)
                    .fill(&INFO, &mut expected)
                    .unwrap();
                let mut out = [0u8; 32];
                vg_extract_expand::<$vg>(&mut out);
                assert_eq!(out, expected);
            }

            #[bench(setup = vg_checked)]
            fn verified_garbage(_: &()) -> [u8; 32] {
                let mut out = [0u8; 32];
                vg_extract_expand::<$vg>(&mut out);
                out
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            fn openssl_setup() -> ossl_evp::Hkdf {
                let mut expected = [0u8; 32];
                rind::hkdf::Salt::new(&$rind, b"salt")
                    .extract(&SECRET)
                    .unwrap()
                    .fill(&INFO, &mut expected)
                    .unwrap();
                openssl_hkdf($digest, false, &SECRET, &expected)
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            #[bench(setup = openssl_setup)]
            fn openssl(kdf: &mut ossl_evp::Hkdf) -> [u8; 32] {
                kdf.derive()
            }
        }

        mod expand {
            use super::*;
            use swole::bench;

            pub(super) fn ring_prk() -> ring::hkdf::Prk {
                ring::hkdf::Salt::new(ring::hkdf::$hkdf, b"salt").extract(&SECRET)
            }

            #[bench(setup = ring_prk)]
            fn ring(prk: &ring::hkdf::Prk) -> [u8; 32] {
                let mut out = [0u8; 32];
                prk.expand(&INFO, Len(32)).unwrap().fill(&mut out).unwrap();
                out
            }

            // aws-lc-rs's `extract` defers extraction to each expansion, so
            // its PRK is computed here instead.
            pub(super) fn aws_prk() -> aws_lc_rs::hkdf::Prk {
                let prk = aws_lc_rs::hmac::sign(
                    &aws_lc_rs::hmac::Key::new(aws_lc_rs::hmac::$hmac, b"salt"),
                    &SECRET,
                );
                aws_lc_rs::hkdf::Prk::new_less_safe(aws_lc_rs::hkdf::$hkdf, prk.as_ref())
            }

            #[bench(setup = aws_prk)]
            fn aws_lc_rs(prk: &aws_lc_rs::hkdf::Prk) -> [u8; 32] {
                let mut out = [0u8; 32];
                prk.expand(&INFO, Len(32)).unwrap().fill(&mut out).unwrap();
                out
            }

            pub(super) fn rind_prk() -> Dit<rind::hkdf::Prk> {
                Dit::hold(rind::hkdf::Salt::new(&$rind, b"salt").extract(&SECRET))
            }

            #[bench(setup = rind_prk)]
            fn rind(prk: &Dit<rind::hkdf::Prk>) -> [u8; 32] {
                let mut out = [0u8; 32];
                prk.fill(&INFO, &mut out).unwrap();
                out
            }

            fn rustcrypto_prk() -> hkdf::GenericHkdf<$rustcrypto> {
                hkdf::GenericHkdf::<$rustcrypto>::new(Some(b"salt"), &SECRET)
            }

            #[bench(setup = rustcrypto_prk)]
            fn rustcrypto(prk: &hkdf::GenericHkdf<$rustcrypto>) -> [u8; 32] {
                let mut out = [0u8; 32];
                prk.expand(INFO[0], &mut out).unwrap();
                out
            }

            $(
                fn libcrux_prk() -> [u8; $prk_len] {
                    let mut prk = [0u8; $prk_len];
                    libcrux_hkdf::extract(
                        libcrux_hkdf::Algorithm::$libcrux,
                        &mut prk,
                        b"salt",
                        &SECRET,
                    )
                    .unwrap();
                    prk
                }

                #[bench(setup = libcrux_prk)]
                fn libcrux(prk: &[u8; $prk_len]) -> [u8; 32] {
                    let mut out = [0u8; 32];
                    libcrux_hkdf::expand(libcrux_hkdf::Algorithm::$libcrux, &mut out, prk, INFO[0])
                        .unwrap();
                    out
                }
            )?

            fn vg_prk() -> <$vg as verified_garbage::hashes::HashFunction>::Output {
                verified_garbage::hmac::Hmac::<$vg>::mac(b"salt", &SECRET)
            }

            #[bench(setup = vg_prk)]
            fn verified_garbage(prk: &<$vg as verified_garbage::hashes::HashFunction>::Output) -> [u8; 32] {
                let mut out = [0u8; 32];
                vg_expand::<$vg>(prk.as_ref(), INFO[0], &mut out);
                out
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            fn openssl_setup() -> ossl_evp::Hkdf {
                let prk = aws_lc_rs::hmac::sign(
                    &aws_lc_rs::hmac::Key::new(aws_lc_rs::hmac::$hmac, b"salt"),
                    &SECRET,
                );
                let mut expected = [0u8; 32];
                rind::hkdf::Salt::new(&$rind, b"salt")
                    .extract(&SECRET)
                    .unwrap()
                    .fill(&INFO, &mut expected)
                    .unwrap();
                openssl_hkdf($digest, true, prk.as_ref(), &expected)
            }

            #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
            #[bench(setup = openssl_setup)]
            fn openssl(kdf: &mut ossl_evp::Hkdf) -> [u8; 32] {
                kdf.derive()
            }
        }

        mod expand_aes_256_gcm_key {
            use std::hint::black_box;

            use super::expand::{aws_prk, ring_prk, rind_prk};
            use super::*;
            use swole::bench;

            // Each key drops inside the call, so its wiping is timed too.
            #[bench(setup = ring_prk)]
            fn ring(prk: &ring::hkdf::Prk) {
                black_box(ring::aead::UnboundKey::from(
                    prk.expand(&INFO, &ring::aead::AES_256_GCM).unwrap(),
                ));
            }

            #[bench(setup = aws_prk)]
            fn aws_lc_rs(prk: &aws_lc_rs::hkdf::Prk) {
                black_box(aws_lc_rs::aead::UnboundKey::from(
                    prk.expand(&INFO, &aws_lc_rs::aead::AES_256_GCM).unwrap(),
                ));
            }

            #[bench(setup = rind_prk)]
            fn rind(prk: &Dit<rind::hkdf::Prk>) {
                black_box(prk.expand(&INFO, &rind::aead::AES_256_GCM));
            }
        }
    };
}

mod hkdf_sha1 {
    use super::*;

    rows!(
        HKDF_SHA1_FOR_LEGACY_USE_ONLY,
        HMAC_SHA1_FOR_LEGACY_USE_ONLY,
        rind::hkdf::legacy::HKDF_SHA1,
        hkdf::hmac::Hmac<sha1::Sha1>,
        verified_garbage::hashes::sha1::Sha1,
        c"SHA1"
    );
}

mod hkdf_sha256 {
    use super::*;

    rows!(
        HKDF_SHA256,
        HMAC_SHA256,
        rind::hkdf::HKDF_SHA256,
        hkdf::hmac::Hmac<sha2::Sha256>,
        verified_garbage::hashes::sha256::Sha256,
        c"SHA256",
        libcrux(Sha256, 32)
    );
}

mod hkdf_sha384 {
    use super::*;

    rows!(
        HKDF_SHA384,
        HMAC_SHA384,
        rind::hkdf::HKDF_SHA384,
        hkdf::hmac::Hmac<sha2::Sha384>,
        verified_garbage::hashes::sha384::Sha384,
        c"SHA384",
        libcrux(Sha384, 48)
    );
}

mod hkdf_sha512 {
    use super::*;

    rows!(
        HKDF_SHA512,
        HMAC_SHA512,
        rind::hkdf::HKDF_SHA512,
        hkdf::hmac::Hmac<sha2::Sha512>,
        verified_garbage::hashes::sha512::Sha512,
        c"SHA512",
        libcrux(Sha512, 64)
    );
}

fn main() {
    swole::main();
}
