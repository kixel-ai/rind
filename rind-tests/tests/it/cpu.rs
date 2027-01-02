//! Every operation leaves the CPU state it found.

// Legacy SSE code, such as rind's AES-GCM, pays a state transition or a false
// dependency when it follows a 256- or 512-bit kernel that left the upper
// halves of ymm0-15 dirty, so every operation that may run one must return
// with them clean. XINUSE[2] reports that state where `xgetbv` reads XINUSE;
// a CPU or emulator on which `vzeroupper` does not clear it is not checked.
#[cfg(rind_backend = "x86_64")]
#[test]
fn upper_vector_state_left_clean() {
    use core::arch::asm;
    use core::arch::x86_64::{__cpuid_count, _mm256_zeroupper};

    use rind::aead::{Aes128Gcm, Aes256Gcm, ChaCha20Poly1305, Key, Nonce};
    use rind::agreement::{self, X25519};
    use rind::digest::{Sha256, Sha512, digest, legacy::Sha1};
    use rind::kem::{self, Ciphertext, DecapsulationKey, EncapsulationKey};
    use rind::{ecdsa, rsa};

    fn dirty() -> bool {
        let xinuse: u32;
        // SAFETY: the caller checked CPUID for `xgetbv` with ECX = 1.
        unsafe {
            asm!("xgetbv", in("ecx") 1, out("eax") xinuse, out("edx") _, options(nomem, nostack))
        };
        xinuse & 4 != 0
    }
    #[target_feature(enable = "avx")]
    fn zeroupper() {
        _mm256_zeroupper();
    }
    fn vzeroupper() {
        // SAFETY: the caller checked for AVX.
        unsafe { zeroupper() };
    }

    let xgetbv1 = __cpuid_count(0xd, 1).eax & 4 != 0;
    if !std::arch::is_x86_feature_detected!("avx") || !xgetbv1 {
        return;
    }
    vzeroupper();
    if dirty() {
        return;
    }

    // Checks the state as `operation` leaves it, before anything it returns
    // is dropped: dropping a key wipes it, which may clear the state.
    fn check<T>(what: &str, operation: impl FnOnce() -> T) -> T {
        vzeroupper();
        let output = operation();
        assert!(!dirty(), "{what} left the upper vector state dirty");
        output
    }

    let nonce = || Nonce::assume_unique_for_key([0; 12]);
    macro_rules! aead {
        ($($algorithm:ident)*) => {$({
            let name = stringify!($algorithm);
            let key = check(&format!("{name} key"), || {
                Key::<$algorithm>::new(&core::array::from_fn(|_| 1))
            });
            for len in [32, 1200, 16384] {
                for aad in [&[&b"aad"[..]][..], &[b"a", b"ad"]] {
                    let mut data = vec![2; len];
                    let tag = check(&format!("{name} seal {len}"), || {
                        key.seal_in_place_separate_tag(nonce(), aad, &mut data)
                            .unwrap()
                    });
                    data.extend_from_slice(tag.as_ref());
                    check(&format!("{name} open {len}"), || {
                        key.open_in_place(&[0; 12], aad, &mut data).unwrap().len()
                    });
                }
            }
            check(&format!("{name} key drop"), || drop(key));
        })*};
    }
    aead!(Aes128Gcm Aes256Gcm ChaCha20Poly1305);

    // Each set's compression widths take their own routines.
    fn mlkem<A: kem::Algorithm>(name: &str) {
        let dk = check(&format!("{name} generate"), || {
            DecapsulationKey::<A>::generate().unwrap()
        });
        let ek = EncapsulationKey::<A>::new(dk.public_key().as_ref()).unwrap();
        let (ciphertext, secret) =
            check(&format!("{name} encapsulate"), || ek.encapsulate().unwrap());
        let ciphertext = Ciphertext::<A>::new(ciphertext.as_ref()).unwrap();
        let decapsulated = check(&format!("{name} decapsulate"), || {
            dk.decapsulate(&ciphertext)
        });
        check(&format!("{name} secret drop"), || {
            drop((secret, decapsulated))
        });
    }
    mlkem::<kem::MlKem512>("ML-KEM-512");
    mlkem::<kem::MlKem768>("ML-KEM-768");
    mlkem::<kem::MlKem1024>("ML-KEM-1024");
    mlkem::<kem::XWing>("X-Wing");

    let _ = check("SHA-1", || digest::<Sha1>(&[3; 4096]));
    let _ = check("SHA-256", || digest::<Sha256>(&[3; 4096]));
    let _ = check("SHA-512", || digest::<Sha512>(&[3; 4096]));
    fn check_ecdsa<S: ecdsa::Scheme>(algorithm: &str) {
        let key = check(&format!("{algorithm:?} generate"), || {
            ecdsa::KeyPair::<S>::generate().unwrap()
        });
        let _ = check(&format!("{algorithm:?} sign"), || {
            key.sign(b"message").unwrap()
        });
    }
    check_ecdsa::<ecdsa::P256Sha256Asn1>("P256");
    check_ecdsa::<ecdsa::P384Sha384Asn1>("P384");
    let ours = check("X25519 generate", || {
        agreement::PrivateKey::generate(&X25519).unwrap()
    });
    let theirs = agreement::PrivateKey::generate(&X25519)
        .unwrap()
        .public_key()
        .clone();
    let _ = check("X25519 agree", || ours.agree(theirs.as_ref()).unwrap());
    let rsa = rsa::KeyPair::from_pkcs8(include_bytes!(
        "../../../rind/src/high/rsa/rsa2048.pkcs8.der"
    ))
    .unwrap();
    let _ = check("RSA-2048 sign", || {
        rsa.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap()
    });
}
