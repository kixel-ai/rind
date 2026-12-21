macro_rules! load {
    ($module:ident,$file:literal,$alg:ident,$parse:ident,$pkcs8:literal) => {
        mod $module {
            use super::*;
            const DER: &[u8] = include_bytes!($file);
            fn load() -> Key {
                let mut input = b::CBS {
                    data: DER.as_ptr(),
                    len: DER.len(),
                };
                // SAFETY: CBS borrows DER only for parsing. get1 takes a new
                // reference before the generic key is released.
                let key = unsafe {
                    if $pkcs8 {
                        let p = b::EVP_parse_private_key(&mut input);
                        assert!(!p.is_null());
                        let key = b::EVP_PKEY_get1_EC_KEY(p);
                        b::EVP_PKEY_free(p);
                        key
                    } else {
                        b::EC_KEY_parse_private_key(&mut input, std::ptr::null())
                    }
                };
                assert!(!key.is_null());
                Key(key)
            }
            fn setup() {
                let (pk, n) = load().public();
                let expected = rind::ecdsa::KeyPair::$parse(&rind::ecdsa::sign::$alg, DER).unwrap();
                assert_eq!(&pk[..n], expected.public_key().as_ref());
            }
            #[swole::bench(setup = setup)]
            fn boringssl(_: &()) {
                std::hint::black_box(load());
            }
        }
    };
}
