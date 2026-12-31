// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Differential API-parity tests comparing `rind-aws-lc-rs` directly against
//! `aws-lc-rs` across symmetric primitives, AEAD, QUIC, ciphers, digests,
//! HMAC, HKDF, PBKDF2, key wrap, TLS PRF, rand, error, IV, and traits.

#![cfg(not(miri))]

use core::fmt::Debug;

use aws_lc_rs as theirs;
use rind_aws_lc_rs as ours;

macro_rules! both {
    (|$c:ident| $body:expr) => {{
        let ours = {
            use rind_aws_lc_rs as $c;
            $body
        };
        let theirs = {
            use aws_lc_rs as $c;
            $body
        };
        (ours, theirs)
    }};
}

fn assert_send_sync<T: Send + Sync>() {}
fn assert_copy_clone<T: Copy + Clone>() {}
fn assert_eq<T: Eq + PartialEq>() {}

#[track_caller]
fn same_debug(ours: &dyn Debug, theirs: &dyn Debug) {
    assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
}

#[test]
fn init_and_error_and_iv_api_parity() {
    ours::init();
    theirs::init();

    // Error Display, Debug, deprecated Error::description, Error::cause, conversions.
    #[allow(deprecated)]
    {
        use std::error::Error as _;
        assert_eq!(
            ours::error::Unspecified.to_string(),
            theirs::error::Unspecified.to_string()
        );
        assert_eq!(
            ours::error::Unspecified.description(),
            theirs::error::Unspecified.description()
        );
        assert!(ours::error::Unspecified.cause().is_none());
        assert!(theirs::error::Unspecified.cause().is_none());
    }
    same_debug(&ours::error::Unspecified, &theirs::error::Unspecified);

    let o_unit = ours::error::KeyRejected::from(());
    let t_unit = theirs::error::KeyRejected::from(());
    assert_eq!(o_unit.description_(), t_unit.description_());
    #[allow(deprecated)]
    {
        use std::error::Error as _;
        assert_eq!(o_unit.description(), t_unit.description());
    }
    assert_eq!(
        ours::error::Unspecified::from(o_unit),
        ours::error::Unspecified
    );
    assert_eq!(
        theirs::error::Unspecified::from(t_unit),
        theirs::error::Unspecified
    );

    // IV FixedLength: size(), try_from(&[u8]), TryInto<[u8; N]>.
    let (o, t) = both!(|c| {
        let iv = c::iv::FixedLength::<16>::try_from(&[7u8; 16][..]).unwrap();
        let bad_short = c::iv::FixedLength::<16>::try_from(&[7u8; 15][..]).is_ok();
        let bad_long = c::iv::FixedLength::<16>::try_from(&[7u8; 17][..]).is_ok();
        let size = iv.size();
        let arr: [u8; 16] = iv.try_into().unwrap();
        (size, arr, bad_short, bad_long)
    });
    assert_eq!(o, t);
}

#[test]
fn aead_and_quic_api_parity() {
    // Traits.
    assert_send_sync::<ours::aead::Algorithm>();
    assert_eq::<ours::aead::Algorithm>();
    assert_send_sync::<ours::aead::Tag>();
    assert_send_sync::<ours::aead::UnboundKey>();
    assert_send_sync::<ours::aead::LessSafeKey>();
    assert_send_sync::<ours::aead::SealingKey<ours::aead::nonce_sequence::Counter32>>();
    assert_send_sync::<ours::aead::OpeningKey<ours::aead::nonce_sequence::Counter32>>();
    assert_send_sync::<ours::aead::quic::Algorithm>();
    assert_send_sync::<ours::aead::quic::HeaderProtectionKey>();

    // Key sizes, algorithm accessors, nonce sizes, Nonce::from(&[u8; 16]).
    let (o, t) = both!(|c| {
        let mut key_checks = Vec::new();
        for alg in [
            &c::aead::AES_128_GCM,
            &c::aead::AES_192_GCM,
            &c::aead::AES_256_GCM,
            &c::aead::CHACHA20_POLY1305,
        ] {
            let k = alg.key_len();
            let sizes: Vec<bool> = [0, 1, k / 2, k - 1, k, k + 1, k * 2]
                .into_iter()
                .map(|len| c::aead::UnboundKey::new(alg, &vec![5u8; len]).is_ok())
                .collect();
            let uk = c::aead::UnboundKey::new(alg, &vec![5u8; k]).unwrap();
            let uk_alg = uk.algorithm() == alg;
            let lsk = c::aead::LessSafeKey::new(uk);
            let lsk_alg = lsk.algorithm() == alg;
            key_checks.push((
                alg.key_len(),
                alg.tag_len(),
                alg.nonce_len(),
                sizes,
                uk_alg,
                lsk_alg,
            ));
        }
        let nonce_sizes: Vec<bool> = [0, 1, 6, 11, 12, 13, 16, 24]
            .into_iter()
            .map(|len| c::aead::Nonce::try_assume_unique_for_key(&vec![9u8; len]).is_ok())
            .collect();
        let iv16 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        let from_iv16 = c::aead::Nonce::from(&iv16).as_ref().to_vec();
        (key_checks, nonce_sizes, from_iv16)
    });
    assert_eq!(o, t);

    // BoundKey (SealingKey / OpeningKey), prepare_nonce, Counter32 & Counter64
    // builders/accessors/exhaustion, deprecated seal_in_place, open_within
    // success across prefixes, open_separate_gather success, and Debug.
    let (o, t) = both!(|c| {
        use c::aead::BoundKey as _;
        use c::aead::NonceSequence as _;

        let mut c32 = c::aead::nonce_sequence::Counter32Builder::default()
            .limit(2)
            .build();
        let c32_init = (
            c32.generated(),
            c32.counter(),
            c32.identifier(),
            c32.limit(),
        );
        let n1 = c32.advance().unwrap().as_ref().to_vec();
        let c32_after = (c32.generated(), c32.counter());

        let mut c64 = c::aead::nonce_sequence::Counter64Builder::default()
            .identifier([1, 2, 3, 4])
            .counter(10)
            .limit(2)
            .build();
        let c64_init = (
            c64.generated(),
            c64.counter(),
            c64.identifier(),
            c64.limit(),
        );
        let c64_n1 = c64.advance().unwrap().as_ref().to_vec();
        let c64_n2 = c64.advance().unwrap().as_ref().to_vec();
        let c64_exhausted = c64.advance().is_ok();
        let c64_after = (c64.generated(), c64.counter());

        let key_bytes = [0x42u8; 32];
        let make_c32 = || {
            c::aead::nonce_sequence::Counter32Builder::new()
                .limit(3)
                .build()
        };
        let mut sealer = c::aead::SealingKey::new(
            c::aead::UnboundKey::new(&c::aead::AES_256_GCM, &key_bytes).unwrap(),
            make_c32(),
        );
        let mut opener = c::aead::OpeningKey::new(
            c::aead::UnboundKey::new(&c::aead::AES_256_GCM, &key_bytes).unwrap(),
            make_c32(),
        );
        let aad = || c::aead::Aad::from(b"aad");
        let msg = b"bound key roundtrip";

        let mut b1 = msg.to_vec();
        sealer.seal_in_place_append_tag(aad(), &mut b1).unwrap();
        let o1 = opener.open_in_place(aad(), &mut b1).unwrap().to_vec();

        // prepare_nonce on SealingKey and OpeningKey.
        let prep_s = sealer.prepare_nonce().unwrap();
        let prep_o = opener.prepare_nonce().unwrap();
        let prep_nonces_eq = prep_s.nonce().as_ref() == prep_o.nonce().as_ref();
        let prep_debug = (format!("{prep_s:?}"), format!("{prep_o:?}"));
        let mut b2 = msg.to_vec();
        let tag2 = prep_s.seal_in_place_separate_tag(aad(), &mut b2).unwrap();
        let mut b2_prefixed = [b"xyz".as_slice(), &b2, tag2.as_ref()].concat();
        let o2 = prep_o
            .open_within(aad(), &mut b2_prefixed, 3..)
            .unwrap()
            .to_vec();

        // Third nonce via deprecated seal_in_place.
        #[allow(deprecated)]
        let o3 = {
            let mut b3 = msg.to_vec();
            sealer.seal_in_place(aad(), &mut b3).unwrap();
            opener.open_in_place(aad(), &mut b3).unwrap().to_vec()
        };

        // Fourth prepare_nonce hits Counter32 limit.
        let exhausted = sealer.prepare_nonce().is_ok();

        // LessSafeKey open_within across prefixes & open_separate_gather success.
        let lsk = c::aead::LessSafeKey::new(
            c::aead::UnboundKey::new(&c::aead::CHACHA20_POLY1305, &key_bytes).unwrap(),
        );
        let nonce = || c::aead::Nonce::assume_unique_for_key([7u8; 12]);
        let mut ct = msg.to_vec();
        let tag = lsk
            .seal_in_place_separate_tag(nonce(), aad(), &mut ct)
            .unwrap();
        let mut gather_out = vec![0u8; msg.len()];
        lsk.open_separate_gather(nonce(), aad(), &ct, tag.as_ref(), &mut gather_out)
            .unwrap();
        let mut prefix_ok = Vec::new();
        for p in [0usize, 1, 5, 13, 15, 16, 17] {
            let mut buf = vec![0xaa; p];
            buf.extend_from_slice(&ct);
            buf.extend_from_slice(tag.as_ref());
            prefix_ok.push(lsk.open_within(nonce(), aad(), &mut buf, p..).unwrap() == msg);
        }

        // Debug strings.
        let dbg_uk = format!(
            "{:?}",
            c::aead::UnboundKey::new(&c::aead::AES_128_GCM, &[0; 16]).unwrap()
        );
        let dbg_lsk = format!("{lsk:?}");
        let dbg_sk = format!("{sealer:?}");
        let dbg_ok = format!("{opener:?}");
        let dbg_tag = format!("{tag:?}");

        (
            (c32_init, n1, c32_after),
            (c64_init, c64_n1, c64_n2, c64_exhausted, c64_after),
            (o1, prep_nonces_eq, prep_debug, o2, o3, exhausted),
            (gather_out, prefix_ok),
            (dbg_uk, dbg_lsk, dbg_sk, dbg_ok, dbg_tag),
        )
    });
    assert_eq!(o, t);

    // RandomizedNonceKey: AES-128/256-GCM succeed, ChaCha20 & wrong key len rejected.
    let (o, t) = both!(|c| {
        let chacha_ok =
            c::aead::RandomizedNonceKey::new(&c::aead::CHACHA20_POLY1305, &[1; 32]).is_ok();
        let bad_len_ok = c::aead::RandomizedNonceKey::new(&c::aead::AES_128_GCM, &[1; 15]).is_ok();
        let mut roundtrips = Vec::new();
        for alg in [&c::aead::AES_128_GCM, &c::aead::AES_256_GCM] {
            let key = c::aead::RandomizedNonceKey::new(alg, &vec![3u8; alg.key_len()]).unwrap();
            let alg_eq = key.algorithm() == alg;
            let aad = || c::aead::Aad::from(b"rand");
            let mut buf = b"hello randomized".to_vec();
            let nonce = key.seal_in_place_append_tag(aad(), &mut buf).unwrap();
            let pt1 = key.open_in_place(nonce, aad(), &mut buf).unwrap().to_vec();

            let mut buf2 = b"separate tag".to_vec();
            let (nonce2, tag2) = key.seal_in_place_separate_tag(aad(), &mut buf2).unwrap();
            buf2.extend_from_slice(tag2.as_ref());
            let pt2 = key
                .open_in_place(nonce2, aad(), &mut buf2)
                .unwrap()
                .to_vec();
            roundtrips.push((alg_eq, pt1, pt2));
        }
        (chacha_ok, bad_len_ok, roundtrips)
    });
    assert_eq!(o, t);

    // TlsRecordSealingKey / TlsRecordOpeningKey reject ChaCha20-Poly1305, and
    // TlsRecordOpeningKey opens TLS 1.2 & 1.3 records (open_in_place + open_within).
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for proto in [c::aead::TlsProtocolId::TLS12, c::aead::TlsProtocolId::TLS13] {
            let chacha_seal =
                c::aead::TlsRecordSealingKey::new(&c::aead::CHACHA20_POLY1305, proto, &[1; 32])
                    .is_ok();
            let chacha_open =
                c::aead::TlsRecordOpeningKey::new(&c::aead::CHACHA20_POLY1305, proto, &[1; 32])
                    .is_ok();
            let mut sk =
                c::aead::TlsRecordSealingKey::new(&c::aead::AES_128_GCM, proto, &[2; 16]).unwrap();
            let ok =
                c::aead::TlsRecordOpeningKey::new(&c::aead::AES_128_GCM, proto, &[2; 16]).unwrap();
            let nonce1 =
                || c::aead::Nonce::assume_unique_for_key([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]);
            let nonce2 =
                || c::aead::Nonce::assume_unique_for_key([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]);
            let aad = || c::aead::Aad::from(b"tls");
            let mut rec1 = b"record one".to_vec();
            sk.seal_in_place_append_tag(nonce1(), aad(), &mut rec1)
                .unwrap();
            let pt1 = ok
                .open_in_place(nonce1(), aad(), &mut rec1)
                .unwrap()
                .to_vec();

            let mut rec2 = b"record two".to_vec();
            sk.seal_in_place_append_tag(nonce2(), aad(), &mut rec2)
                .unwrap();
            let mut prefixed = [b"hdr!".as_slice(), &rec2].concat();
            let pt2 = ok
                .open_within(nonce2(), aad(), &mut prefixed, 4..)
                .unwrap()
                .to_vec();
            out.push((chacha_seal, chacha_open, pt1, pt2));
        }
        out
    });
    assert_eq!(o, t);

    // Custom Extend<&u8> + AsMut<[u8]> soundness (short/no-grow/shrinking) for
    // LessSafeKey, RandomizedNonceKey, and TlsRecordSealingKey.
    #[derive(Clone)]
    struct BadBuf {
        data: Vec<u8>,
        mode: u8, // 0 = no-grow, 1 = short-extend (half), 2 = shrink
    }
    impl AsRef<[u8]> for BadBuf {
        fn as_ref(&self) -> &[u8] {
            &self.data
        }
    }
    impl AsMut<[u8]> for BadBuf {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut self.data
        }
    }
    impl<'a> Extend<&'a u8> for BadBuf {
        fn extend<T: IntoIterator<Item = &'a u8>>(&mut self, iter: T) {
            match self.mode {
                0 => {}
                1 => self.data.extend(iter.into_iter().take(4).copied()),
                _ => {
                    self.data.truncate(1);
                }
            }
        }
    }
    let (o, t) = both!(|c| {
        let lsk = c::aead::LessSafeKey::new(
            c::aead::UnboundKey::new(&c::aead::AES_128_GCM, &[7; 16]).unwrap(),
        );
        let rnk = c::aead::RandomizedNonceKey::new(&c::aead::AES_128_GCM, &[7; 16]).unwrap();
        let mut tls = c::aead::TlsRecordSealingKey::new(
            &c::aead::AES_128_GCM,
            c::aead::TlsProtocolId::TLS13,
            &[7; 16],
        )
        .unwrap();
        let mut out = Vec::new();
        for mode in 0..3u8 {
            let mut b1 = BadBuf {
                data: b"payload".to_vec(),
                mode,
            };
            let r1 = lsk
                .seal_in_place_append_tag(
                    c::aead::Nonce::assume_unique_for_key([1; 12]),
                    c::aead::Aad::empty(),
                    &mut b1,
                )
                .is_ok();
            let mut b2 = BadBuf {
                data: b"payload".to_vec(),
                mode,
            };
            let r2 = rnk
                .seal_in_place_append_tag(c::aead::Aad::empty(), &mut b2)
                .is_ok();
            let mut b3 = BadBuf {
                data: b"payload".to_vec(),
                mode,
            };
            let r3 = tls
                .seal_in_place_append_tag(
                    c::aead::Nonce::assume_unique_for_key([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]),
                    c::aead::Aad::empty(),
                    &mut b3,
                )
                .is_ok();
            out.push((r1, r2, r3));
        }
        // Failed TLS appends above must not have consumed nonce 5.
        let mut ok_buf = b"payload".to_vec();
        let tls_reuse = tls
            .seal_in_place_append_tag(
                c::aead::Nonce::assume_unique_for_key([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]),
                c::aead::Aad::empty(),
                &mut ok_buf,
            )
            .is_ok();
        (out, tls_reuse)
    });
    assert_eq!(o, t);

    // seal_out_of_place_append reuses Vec capacity without reallocating.
    #[cfg(feature = "alloc")]
    {
        let key = ours::aead::LessSafeKey::new(
            ours::aead::UnboundKey::new(&ours::aead::AES_128_GCM, &[7; 16]).unwrap(),
        );
        let mut out = Vec::with_capacity(64);
        let ptr = out.as_ptr();
        key.seal_out_of_place_append(
            ours::aead::Nonce::assume_unique_for_key([1; 12]),
            ours::aead::Aad::empty(),
            b"hello",
            b"extra",
            &mut out,
        )
        .unwrap();
        assert_eq!(out.as_ptr(), ptr);
    }

    // Multi-threaded LessSafeKey usage.
    let key = std::sync::Arc::new(ours::aead::LessSafeKey::new(
        ours::aead::UnboundKey::new(&ours::aead::AES_128_GCM, &[7; 16]).unwrap(),
    ));
    let handles: Vec<_> = (0..4u8)
        .map(|i| {
            let key = std::sync::Arc::clone(&key);
            std::thread::spawn(move || {
                let mut buf = b"threaded".to_vec();
                let nonce = ours::aead::Nonce::assume_unique_for_key([i; 12]);
                key.seal_in_place_append_tag(nonce, ours::aead::Aad::empty(), &mut buf)
                    .unwrap();
                let nonce = ours::aead::Nonce::assume_unique_for_key([i; 12]);
                let pt = key
                    .open_in_place(nonce, ours::aead::Aad::empty(), &mut buf)
                    .unwrap();
                assert_eq!(pt, b"threaded");
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }

    // QUIC invalid key lengths & sample lengths.
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for alg in [
            &c::aead::quic::AES_128,
            &c::aead::quic::AES_256,
            &c::aead::quic::CHACHA20,
        ] {
            let k = alg.key_len();
            let keys: Vec<bool> = [0, k - 1, k, k + 1]
                .into_iter()
                .map(|l| c::aead::quic::HeaderProtectionKey::new(alg, &vec![1u8; l]).is_ok())
                .collect();
            let hp = c::aead::quic::HeaderProtectionKey::new(alg, &vec![1u8; k]).unwrap();
            let samples: Vec<bool> = [0, 15, 16, 17]
                .into_iter()
                .map(|l| hp.new_mask(&vec![0x5a; l]).is_ok())
                .collect();
            out.push((keys, samples));
        }
        out
    });
    assert_eq!(o, t);
}

/// A bound key's own calls each take one nonce, whether or not the call then
/// succeeds, and every one fails once the sequence ends.
#[test]
fn bound_keys_take_one_nonce_per_call() {
    let (o, t) = both!(|c| {
        use c::aead::{AES_128_GCM, Aad, BoundKey as _, Nonce, UnboundKey};
        let key = || UnboundKey::new(&AES_128_GCM, &[7; 16]).unwrap();
        let sequence = || {
            c::aead::nonce_sequence::Counter32Builder::new()
                .limit(3)
                .build()
        };
        let mut sealer = c::aead::SealingKey::new(key(), sequence());
        let mut opener = c::aead::OpeningKey::new(key(), sequence());
        let aad = || Aad::from(b"aad");

        let mut sealed = Vec::new();
        for _ in 0..5 {
            let mut in_out = b"message".to_vec();
            sealed.push(
                sealer
                    .seal_in_place_separate_tag(aad(), &mut in_out)
                    .ok()
                    .map(|tag| [&in_out[..], tag.as_ref()].concat()),
            );
        }
        let mut appended = b"message".to_vec();
        let append = sealer
            .seal_in_place_append_tag(aad(), &mut appended)
            .is_ok();

        // The second record is altered, so the third opens only if refusing it
        // took a nonce.
        let mut opened = Vec::new();
        for (i, record) in sealed.iter().flatten().enumerate() {
            let mut prefixed = [b"head", &record[..]].concat();
            prefixed[4] ^= u8::from(i == 1);
            opened.push(
                opener
                    .open_within(aad(), &mut prefixed, 4..)
                    .ok()
                    .map(|plaintext| plaintext.to_vec()),
            );
        }
        let mut record = sealed[0].clone().unwrap();
        let exhausted = (
            opener.open_in_place(aad(), &mut record).is_ok(),
            opener.open_within(aad(), &mut record, 0..).is_ok(),
            opener.prepare_nonce().is_ok(),
        );

        // The unbound key's deprecated name for `seal_in_place_append_tag`.
        let mut renamed = b"message".to_vec();
        #[allow(deprecated)]
        c::aead::LessSafeKey::new(key())
            .seal_in_place(Nonce::assume_unique_for_key([1; 12]), aad(), &mut renamed)
            .unwrap();
        (sealed, append, appended, opened, exhausted, record, renamed)
    });
    assert_eq!(o, t);
    assert_eq!(
        o.3,
        [Some(b"message".to_vec()), None, Some(b"message".to_vec())]
    );
}

#[test]
fn cipher_api_parity() {
    // AES-192 key length validation, algorithm()/mode() accessors, Debug,
    // random-IV encrypt()+decrypt() roundtrips, unpadded CBC non-multiple
    // rejection, and DecryptionContext::None rejection.
    let (o, t) = both!(|c| {
        let aes192_lens: Vec<bool> = [0, 16, 23, 24, 25, 32]
            .into_iter()
            .map(|l| c::cipher::UnboundCipherKey::new(&c::cipher::AES_192, &vec![7u8; l]).is_ok())
            .collect();

        let uk = || c::cipher::UnboundCipherKey::new(&c::cipher::AES_128, &[7u8; 16]).unwrap();
        let dbg_uk = format!("{:?}", uk());
        let enc_ctr = c::cipher::EncryptingKey::ctr(uk()).unwrap();
        let dec_ctr = c::cipher::DecryptingKey::ctr(uk()).unwrap();
        let enc_cbc = c::cipher::EncryptingKey::cbc(uk()).unwrap();
        let dec_cbc = c::cipher::DecryptingKey::cbc(uk()).unwrap();
        let enc_pad = c::cipher::PaddedBlockEncryptingKey::cbc_pkcs7(uk()).unwrap();
        let dec_pad = c::cipher::PaddedBlockDecryptingKey::cbc_pkcs7(uk()).unwrap();

        let accessors = (
            enc_ctr.algorithm() == &c::cipher::AES_128,
            dec_ctr.algorithm() == &c::cipher::AES_128,
            enc_cbc.algorithm() == &c::cipher::AES_128,
            dec_cbc.algorithm() == &c::cipher::AES_128,
            enc_pad.algorithm() == &c::cipher::AES_128,
            dec_pad.algorithm() == &c::cipher::AES_128,
            enc_ctr.mode() == c::cipher::OperatingMode::CTR,
            dec_ctr.mode() == c::cipher::OperatingMode::CTR,
            enc_cbc.mode() == c::cipher::OperatingMode::CBC,
            dec_cbc.mode() == c::cipher::OperatingMode::CBC,
            enc_pad.mode() == c::cipher::OperatingMode::CBC,
            dec_pad.mode() == c::cipher::OperatingMode::CBC,
        );
        let debugs = (
            dbg_uk,
            format!("{enc_ctr:?}"),
            format!("{dec_ctr:?}"),
            format!("{enc_pad:?}"),
            format!("{dec_pad:?}"),
            format!(
                "{:?}",
                c::cipher::DecryptionContext::Iv128(c::iv::FixedLength::from([1u8; 16]))
            ),
        );

        // Random-IV roundtrips.
        let mut cbc_ok = Vec::new();
        for len in [0usize, 16, 32, 48] {
            let plain = vec![0x33u8; len];
            let mut buf = plain.clone();
            let ctx = enc_cbc.encrypt(&mut buf).unwrap();
            let dec = dec_cbc.decrypt(&mut buf, ctx).unwrap();
            cbc_ok.push(dec == plain.as_slice());
        }
        let mut bad_cbc = vec![0u8; 15];
        let cbc_non_block = enc_cbc.encrypt(&mut bad_cbc).is_ok();

        let mut ctr_ok = Vec::new();
        let mut pad_ok = Vec::new();
        for len in [0usize, 1, 15, 16, 17, 50] {
            let plain = vec![0x55u8; len];
            let mut buf = plain.clone();
            let ctx = enc_ctr.encrypt(&mut buf).unwrap();
            let dec = dec_ctr.decrypt(&mut buf, ctx).unwrap();
            ctr_ok.push(dec == plain.as_slice());

            let mut buf2 = plain.clone();
            let ctx2 = enc_pad.encrypt(&mut buf2).unwrap();
            let dec2 = dec_pad.decrypt(&mut buf2, ctx2).unwrap();
            pad_ok.push(dec2 == plain.as_slice());
        }

        // DecryptionContext::None rejected cleanly.
        let none_ctr = dec_ctr
            .decrypt(&mut [0u8; 16], c::cipher::DecryptionContext::None)
            .is_ok();
        let none_cbc = dec_cbc
            .decrypt(&mut [0u8; 16], c::cipher::DecryptionContext::None)
            .is_ok();
        let none_pad = dec_pad
            .decrypt(&mut [0u8; 16], c::cipher::DecryptionContext::None)
            .is_ok();

        (
            aes192_lens,
            accessors,
            debugs,
            cbc_ok,
            cbc_non_block,
            ctr_ok,
            pad_ok,
            (none_ctr, none_cbc, none_pad),
        )
    });
    assert_eq!(o, t);
}

#[test]
fn digest_hmac_hkdf_pbkdf2_api_parity() {
    // Digest Context::clone/algorithm, Digest::algorithm/clone, Debug.
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        for alg in [
            &c::digest::SHA1_FOR_LEGACY_USE_ONLY,
            &c::digest::SHA256,
            &c::digest::SHA384,
            &c::digest::SHA512,
            &c::digest::SHA512_256,
            &c::digest::SHA3_256,
            &c::digest::SHA3_384,
            &c::digest::SHA3_512,
        ] {
            let mut ctx = c::digest::Context::new(alg);
            assert_eq!(ctx.algorithm(), alg);
            ctx.update(b"hello ");
            let mut cloned = ctx.clone();
            ctx.update(b"world");
            cloned.update(b"world");
            let d1 = ctx.finish();
            let d2 = cloned.finish();
            let d3 = d1;
            assert_eq!(d1.algorithm(), alg);
            assert_eq!(d2.as_ref(), d3.as_ref());
            out.push((format!("{alg:?}"), format!("{d1:?}")));
        }
        out
    });
    assert_eq!(o, t);

    // HMAC: tag_len, PartialEq, Key::algorithm, Key::generate, Context::clone,
    // Tag::clone, sign_to_buffer, verify rejections, Debug, Send+Sync + threads.
    assert_send_sync::<ours::hmac::Key>();
    let (o, t) = both!(|c| {
        let mut out = Vec::new();
        let algs = [
            c::hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY,
            c::hmac::HMAC_SHA256,
            c::hmac::HMAC_SHA384,
            c::hmac::HMAC_SHA512,
        ];
        for (i, &alg) in algs.iter().enumerate() {
            let key = c::hmac::Key::new(alg, b"secret-key");
            assert_eq!(key.algorithm(), alg);
            assert_ne!(alg, algs[(i + 1) % 4]);
            let mut ctx = c::hmac::Context::with_key(&key);
            ctx.update(b"part1");
            let mut cloned = ctx.clone();
            ctx.update(b"part2");
            cloned.update(b"part2");
            let tag = ctx.sign();
            let tag_clone = tag;
            assert_eq!(tag.as_ref(), cloned.sign().as_ref());

            let tlen = alg.tag_len();
            let mut exact = vec![0u8; tlen];
            let s_exact = c::hmac::sign_to_buffer(&key, b"part1part2", &mut exact)
                .unwrap()
                .to_vec();
            let mut over = vec![0u8; tlen + 4];
            let s_over = c::hmac::sign_to_buffer(&key, b"part1part2", &mut over)
                .unwrap()
                .to_vec();
            let s_short =
                c::hmac::sign_to_buffer(&key, b"part1part2", &mut vec![0u8; tlen - 1]).is_ok();
            let s_empty = c::hmac::sign_to_buffer(&key, b"part1part2", &mut []).is_ok();

            let mut flipped = tag_clone.as_ref().to_vec();
            flipped[tlen - 1] ^= 0x80;
            let extended = [tag_clone.as_ref(), &[0u8]].concat();
            let verify_checks = (
                c::hmac::verify(&key, b"part1part2", tag_clone.as_ref()).is_ok(),
                c::hmac::verify(&key, b"part1part2", &flipped).is_ok(),
                c::hmac::verify(&key, b"part1part2", &tag_clone.as_ref()[..tlen - 1]).is_ok(),
                c::hmac::verify(&key, b"part1part2", &[]).is_ok(),
                c::hmac::verify(&key, b"part1part2", &extended).is_ok(),
            );

            // Key::generate smoke test.
            let rng = c::rand::SystemRandom::new();
            let gen_key = c::hmac::Key::generate(alg, &rng).unwrap();
            let gen_tag = c::hmac::sign(&gen_key, b"msg");
            let gen_ok = c::hmac::verify(&gen_key, b"msg", gen_tag.as_ref()).is_ok();

            out.push((
                tlen,
                format!("{alg:?}"),
                format!("{key:?}"),
                format!("{:?}", c::hmac::Context::with_key(&key)),
                s_exact,
                s_over,
                s_short,
                s_empty,
                verify_checks,
                gen_ok,
            ));
        }
        out
    });
    assert_eq!(o, t);

    // Multi-threaded HMAC & HKDF.
    let hmac_key = std::sync::Arc::new(ours::hmac::Key::new(ours::hmac::HMAC_SHA256, b"key"));
    let salt = std::sync::Arc::new(ours::hkdf::Salt::new(ours::hkdf::HKDF_SHA256, b"salt"));
    let handles: Vec<_> = (0..4)
        .map(|_| {
            let k = std::sync::Arc::clone(&hmac_key);
            let s = std::sync::Arc::clone(&salt);
            std::thread::spawn(move || {
                let tag = ours::hmac::sign(&k, b"msg");
                ours::hmac::verify(&k, b"msg", tag.as_ref()).unwrap();
                let prk = s.extract(b"ikm");
                let mut out = [0u8; 32];
                prk.expand(&[b"info"], ours::hkdf::HKDF_SHA256)
                    .unwrap()
                    .fill(&mut out)
                    .unwrap();
            })
        })
        .collect();
    for h in handles {
        h.join().unwrap();
    }

    // HKDF: Salt::none, Salt::algorithm, Prk::new_less_safe, Prk::clone after
    // drop, Okm::fill wrong len, Okm::len, cross-alg Salt::from(Okm),
    // UnboundCipherKey::from(Okm) for AES_128, Debug, Algorithm Clone/Eq.
    struct Len(usize);
    impl ours::hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    impl theirs::hkdf::KeyType for Len {
        fn len(&self) -> usize {
            self.0
        }
    }
    let (o, t) = both!(|c| {
        let alg = c::hkdf::HKDF_SHA256;
        let alg_clone = alg;
        assert_eq!(alg, alg_clone);
        assert_ne!(alg, c::hkdf::HKDF_SHA384);

        let salt_none = c::hkdf::Salt::none(alg);
        let salt_empty = c::hkdf::Salt::new(alg, &[]);
        assert_eq!(salt_none.algorithm(), alg);

        let prk1 = salt_none.extract(b"ikm");
        let prk2 = salt_empty.extract(b"ikm");
        let prk_cloned = prk1.clone();
        drop(prk1);

        let mut b1 = [0u8; 32];
        let mut b2 = [0u8; 32];
        prk_cloned
            .expand(&[b"info"], Len(32))
            .unwrap()
            .fill(&mut b1)
            .unwrap();
        prk2.expand(&[b"info"], Len(32))
            .unwrap()
            .fill(&mut b2)
            .unwrap();

        let okm = prk2.expand(&[b"info"], Len(4)).unwrap();
        let okm_len = okm.len().0;
        let dbg_okm = format!("{okm:?}");
        let short_ok = okm.fill(&mut [0u8; 3]).is_ok();
        let long_ok = prk2
            .expand(&[b"info"], Len(4))
            .unwrap()
            .fill(&mut [0u8; 5])
            .is_ok();

        let prk_ls = c::hkdf::Prk::new_less_safe(alg, &[0x22u8; 32]);
        let prk_ls_clone = prk_ls.clone();
        drop(prk_ls);
        let mut b3 = [0u8; 32];
        prk_ls_clone
            .expand(&[b"ctx"], Len(32))
            .unwrap()
            .fill(&mut b3)
            .unwrap();

        // Cross-algorithm Salt::from(Okm): HKDF_SHA384 -> HKDF_SHA256.
        let prk384 = c::hkdf::Salt::new(c::hkdf::HKDF_SHA384, b"s").extract(b"k");
        let cross_salt = c::hkdf::Salt::from(prk384.expand(&[b"x"], c::hkdf::HKDF_SHA256).unwrap());
        let mut cross_out = [0u8; 16];
        cross_salt
            .extract(b"ikm2")
            .expand(&[b"y"], Len(16))
            .unwrap()
            .fill(&mut cross_out)
            .unwrap();

        // UnboundCipherKey::from(Okm) for AES_128.
        let aes128 =
            c::cipher::UnboundCipherKey::from(prk2.expand(&[b"aes"], &c::cipher::AES_128).unwrap());
        let enc = c::cipher::EncryptingKey::ctr(aes128).unwrap();
        let mut msg = b"aes128 hkdf".to_vec();
        enc.less_safe_encrypt(
            &mut msg,
            c::cipher::EncryptionContext::Iv128(c::iv::FixedLength::from([3u8; 16])),
        )
        .unwrap();

        let debugs = (
            format!("{alg:?}"),
            format!("{salt_empty:?}"),
            format!("{prk2:?}"),
            dbg_okm,
        );
        (
            b1, b2, okm_len, short_ok, long_ok, b3, cross_out, msg, debugs,
        )
    });
    assert_eq!(o, t);

    // Documented difference: rind-aws-lc-rs accepts Prk::new_less_safe > 64 bytes.
    let wide = ours::hkdf::Prk::new_less_safe(ours::hkdf::HKDF_SHA256, &[0x55u8; 100]);
    let mut wide_out = [0u8; 32];
    wide.expand(&[b"info"], Len(32))
        .unwrap()
        .fill(&mut wide_out)
        .unwrap();

    // PBKDF2: nothing to derive is fine, and verifies nothing.
    let (o, t) = both!(|c| {
        let iterations = core::num::NonZeroU32::MIN;
        let algorithm = c::pbkdf2::PBKDF2_HMAC_SHA256;
        c::pbkdf2::derive(algorithm, iterations, b"salt", b"secret", &mut []);
        c::pbkdf2::verify(algorithm, iterations, b"salt", b"secret", &[]).is_ok()
    });
    assert_eq!((o, t), (false, false));

    // PBKDF2 Algorithm Copy/Clone/PartialEq.
    assert_copy_clone::<ours::pbkdf2::Algorithm>();
    assert!(ours::pbkdf2::PBKDF2_HMAC_SHA256 == ours::pbkdf2::PBKDF2_HMAC_SHA256);
    assert!(ours::pbkdf2::PBKDF2_HMAC_SHA256 != ours::pbkdf2::PBKDF2_HMAC_SHA512);
}

#[test]
fn key_wrap_tls_prf_and_rand_api_parity() {
    use ours::rand::SecureRandom as _;

    // Key Wrap: BlockCipher accessors, AesKek::block_cipher_id, Debug, buffer/length edge cases.
    let (o, t) = both!(|c| {
        use c::key_wrap::{BlockCipher as _, KeyWrap as _, KeyWrapPadded as _};

        let meta = (
            c::key_wrap::AES_128.key_len(),
            c::key_wrap::AES_256.key_len(),
            format!("{:?}", c::key_wrap::AES_128.id()),
            format!("{:?}", c::key_wrap::AES_256.id()),
        );
        let kek = || c::key_wrap::AesKek::new(&c::key_wrap::AES_128, &[0x11u8; 16]).unwrap();
        let dbg = format!("{:?}", kek());
        let id_match = kek().block_cipher_id() == c::key_wrap::BlockCipherId::Aes128;

        let mut buf8 = [0u8; 8];
        let mut buf15 = [0u8; 15];
        let mut buf32 = [0u8; 32];
        let errors = (
            kek().wrap(&[1u8; 16], &mut buf8).is_ok(),
            kek().unwrap(&[], &mut buf32).is_ok(),
            kek().unwrap(&[1u8; 7], &mut buf32).is_ok(),
            kek().unwrap(&[1u8; 16], &mut buf32).is_ok(),
            kek().unwrap(&[1u8; 31], &mut buf32).is_ok(),
            kek().unwrap(&[1u8; 24], &mut buf15).is_ok(),
            kek().wrap_with_padding(&[], &mut buf32).is_ok(),
            kek().wrap_with_padding(&[1u8; 6], &mut buf15).is_ok(),
            kek().unwrap_with_padding(&[1u8; 15], &mut buf32).is_ok(),
            kek().unwrap_with_padding(&[1u8; 24], &mut buf15).is_ok(),
        );
        (meta, dbg, id_match, errors)
    });
    assert_eq!(o, t);

    // TLS PRF: Secret::derive success path & TryInto<[u8; N]> success path.
    let (o, t) = both!(|c| {
        let s1 = c::tls_prf::Secret::new(&c::tls_prf::P_SHA256, b"master secret").unwrap();
        let d1 = s1.derive(b"key expansion", b"seed1234", 48).unwrap();
        let s2 = c::tls_prf::Secret::new(&c::tls_prf::P_SHA256, b"master secret").unwrap();
        let d2 = s2
            .derive_with_seed_concatination(b"key expansion", b"seed", b"1234", 48)
            .unwrap();
        assert_eq!(d1.as_ref(), d2.as_ref());
        let arr: [u8; 48] = d1.try_into().unwrap();
        arr
    });
    assert_eq!(o, t);

    // Rand: SystemRandom traits/Debug, SecureRandom::fill lengths, rand::fill, rand::generate.
    assert_send_sync::<ours::rand::SystemRandom>();
    let o_rng = ours::rand::SystemRandom::new();
    let t_rng = theirs::rand::SystemRandom::new();
    let _ = o_rng.clone();
    same_debug(&o_rng, &t_rng);

    for len in [
        0usize, 1, 2, 3, 96, 255, 256, 257, 4096, 65_535, 65_536, 65_537, 131_072,
    ] {
        let mut buf = vec![0u8; len];
        o_rng.fill(&mut buf).unwrap();
        if len >= 96 {
            assert!(buf.iter().any(|&b| b != 0));
        }
    }
    let mut free_buf = [0u8; 64];
    ours::rand::fill(&mut free_buf).unwrap();
    assert_ne!(free_buf, [0u8; 64]);

    let generated: [u8; 32] = ours::rand::generate(&o_rng).unwrap().expose();
    assert_ne!(generated, [0u8; 32]);
}
